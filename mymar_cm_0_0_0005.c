// Mymar: A tiny, general-purpose context-mixing compressor inspired by PAQ1S.

/*
 * mymar_cm.c - a 7 kivalasztott mintabol allo sorozat tomoritese
 *              (trie + context mixing + match modell + range coder), C99, egy fajl.
 *
 * Fordites:  cc -O2 -std=c99 -o mymar mymar_cm.c
 *
 * Hasznalat:
 *   mymar c [-b MINTA] be ki    tomorites; a blokkmeret mintakban (alap: 1050*1024)
 *   mymar d be ki               kitomorites
 *
 * Bemenet: egy bajt = egy minta sorszama (0..6), gyakorisag szerint: a 0 a leggyakoribb,
 * a 6 a legritkabb. A sorszam -> bitsor leképzes (a tablazat sorai: 0,1,2,23,3,18,22):
 *   0=00000000  1=10000000  2=01000000  3=1001  4=00100000  5=01001  6=10001
 *
 * Fajlformatum: "MYM1", majd blokkok: [varint nsym][u8 tbmax][u8 mmb][range coder bajtok],
 *               a veget nsym = 0 jelzi. A blokkok fuggetlenek (a modell blokkonkent nullarol indul).
 * Memoria: blokkonkent legfeljebb 4 GB (MEM_LIMIT_MB); a kodolo ehhez illeszti a tablameretet,
 *          ezt (tbmax, mmb) a blokk fejlece hordozza, igy a dekodolo ugyanazt epiti fel.
 * Hash: 4-utas vodor (8 bites ellenorzo bajt, csere a legkevesebb megfigyelesu slotra); az utkozes
 *       csak a tomorites aranyat rontja, a helyesseget nem (a ket oldal azonosan cserel).
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define NSYM   7
#define ND     6                  /* dontesi csucsok szama a trie-ben */
#define MAXORD 10
#define MAXIN  (MAXORD + 2)       /* rendek + match + bias */
#define MINLEN 6                  /* match minimum hossz */
#define LIM    255                /* szamlalo felso hatar */
#define BLOCK_DEFAULT ((size_t)1050 * 1024)
#ifndef MEM_LIMIT_MB
#define MEM_LIMIT_MB 4096u
#endif
#define WMAX   (1 << 20)          /* sulykorlat: +-16,0 (16.16 fix pont) */

static const char *STR[NSYM] = {
    "00000000", "10000000", "01000000", "1001", "00100000", "01001", "10001"
};

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdbool.h>

unsigned long long strtoull(const char * restrict nptr, char ** restrict endptr, int base) {
    const char *s = nptr;
    unsigned long long acc = 0;
    int c;
    unsigned long long cutoff;
    int cutlim;
    bool neg = false;
    bool any = false;

    // 1. Kezdõ fehér karakterek (whitespace) átugrása
    while (isspace((unsigned char)*s)) {
        s++;
    }

    // 2. Elõjel kezelése
    if (*s == '-') {
        neg = true;
        s++;
    } else if (*s == '+') {
        s++;
    }

    // 3. Számrendszer (base) meghatározása, ha 0 vagy 16
    if ((base == 0 || base == 16) && *s == '0' && (s[1] == 'x' || s[1] == 'X')) {
        s += 2;
        base = 16;
    } else if (base == 0) {
        base = (*s == '0') ? 8 : 10;
    }

    // Érvénytelen számrendszer ellenõrzése
    if (base < 2 || base > 36) {
        errno = EINVAL;
        if (endptr != NULL) {
            *endptr = (char *)nptr;
        }
        return 0;
    }

    // Túlcsordulás ellenõrzéséhez szükséges határértékek kiszámítása
    cutoff = ULLONG_MAX / (unsigned long long)base;
    cutlim = (int)(ULLONG_MAX % (unsigned long long)base);

    // 4. Számjegyek feldolgozása
    for (;; s++) {
        c = (unsigned char)*s;
        if (isdigit(c)) {
            c -= '0';
        } else if (isalpha(c)) {
            c = tolower(c) - 'a' + 10;
        } else {
            break;
        }

        if (c >= base) {
            break;
        }

        // Túlcsordulás figyelése
        if (acc > cutoff || (acc == cutoff && c > cutlim)) {
            errno = ERANGE;
            acc = ULLONG_MAX;
            // A ciklus fut tovább, hogy az endptr a szám végére mutasson
            any = true;
        } else if (errno != ERANGE) {
            acc = acc * (unsigned long long)base + (unsigned long long)c;
            any = true;
        }
    }

    // 5. endptr beállítása
    if (endptr != NULL) {
        *endptr = (char *)(any ? s : nptr);
    }

    // 6. Negatív elõjel kezelése (C szabvány szerinti kettes komplemens viselkedés)
    if (neg && any && errno != ERANGE) {
        acc = -acc;
    }

    return acc;
}

/* ------------------------------------------------------------------ trie */
static int child[64][2], nnode, dec_of[64], leaf_of[64];
static int nxt[ND][2];            /* >=0: kovetkezo dontes, <0: level (-(sym+1)) */
static int ebit[NSYM][ND];        /* a szimbolum bitje a dontesnel, -1 ha nem erinti */
static int root_dec;

static void trie_build(void)
{
    memset(child, -1, sizeof child);
    memset(leaf_of, -1, sizeof leaf_of);
    memset(ebit, -1, sizeof ebit);
    nnode = 1;
    for (int s = 0; s < NSYM; s++) {
        int n = 0;
        for (const char *c = STR[s]; *c; c++) {
            int b = *c - '0';
            if (child[n][b] < 0) child[n][b] = nnode++;
            n = child[n][b];
        }
        leaf_of[n] = s;
    }
    int nd = 0;
    for (int n = 0; n < nnode; n++)
        dec_of[n] = (child[n][0] >= 0 && child[n][1] >= 0) ? nd++ : -1;
    if (nd != ND) { fprintf(stderr, "trie hiba\n"); exit(1); }
    for (int n = 0; n < nnode; n++) {
        if (dec_of[n] < 0) continue;
        for (int b = 0; b < 2; b++) {
            int m = child[n][b];
            while (dec_of[m] < 0 && leaf_of[m] < 0)
                m = child[m][0] >= 0 ? child[m][0] : child[m][1];
            nxt[dec_of[n]][b] = leaf_of[m] >= 0 ? -(leaf_of[m] + 1) : dec_of[m];
        }
    }
    for (int s = 0; s < NSYM; s++) {
        int n = 0;
        for (const char *c = STR[s]; *c; c++) {
            int b = *c - '0';
            if (dec_of[n] >= 0) ebit[s][dec_of[n]] = b;
            n = child[n][b];
        }
    }
    root_dec = dec_of[0];
}

/* --------------------------------------------------- squash / stretch (lpaq) */
static int squash(int d)
{
    static const int t[33] = { 1,2,3,6,10,16,27,45,73,120,194,310,488,747,1101,1546,
        2047,2549,2994,3348,3607,3785,3901,3975,4022,4050,4068,4079,4085,4089,4092,4093,4094 };
    if (d > 2047) return 4095;
    if (d < -2047) return 0;
    int w = d & 127;
    d = (d >> 7) + 16;
    return (t[d] * (128 - w) + t[d + 1] * w + 64) >> 7;
}
static short stretch_t[4096];
static int32_t rt[LIM + 1];

static void tables_init(void)
{
    int pi = 0;
    for (int x = -2047; x <= 2047; x++) {
        int v = squash(x);
        for (int i = pi; i <= v; i++) stretch_t[i] = (short)x;
        pi = v + 1;
    }
    for (int i = pi; i < 4096; i++) stretch_t[i] = 2047;
    for (int n = 0; n <= LIM; n++) rt[n] = 131072 / (2 * n + 3);
}

/* ----------------------------------------------------------------- modell */
typedef struct { uint16_t p; uint8_t n; uint8_t chk; } slot_t;
typedef struct {
    int k, direct, tb;
    size_t nslots;
    slot_t *t;
    uint64_t key;
    slot_t *cur;
} ord_t;

static uint8_t *H;                 /* az eddigi (es a blokk) mintak */
static size_t pos;
static int nord, mmb;
static ord_t O[MAXORD];
static uint32_t *mm_tab;
static size_t mm_ptr;
static uint32_t mm_len;
static slot_t mm_conf[64], *mm_cslot;
static int mm_on, mm_miss;
static int mm_e;
static int32_t *W, *wcur;
static int nin, x[MAXIN], pr;

static int ilog2z(size_t v) { int l = 0; while (v > 1) { v >>= 1; l++; } return l; }
static int clog2(size_t v) { int l = 0; while (((size_t)1 << l) < v) l++; return l; }

static int choose_orders(size_t nsym, int *ord)
{
    int n = 0;
    for (int k = 1; k <= 5; k++) ord[n++] = k;
    if (nsym >= (size_t)1 << 18) ord[n++] = 6;
    if (nsym >= (size_t)1 << 23) ord[n++] = 8;
    if (nsym >= (size_t)1 << 28) ord[n++] = 10;
    return n;
}

/* egy rend tablamerete: kozvetlen vagy hash, tbmax korlattal */
static size_t order_slots(int k, size_t nsym, int tbmax, int *direct, int *tb)
{
    size_t full = ND;
    for (int i = 0; i < k; i++) full *= 8;
    size_t need = 3 * nsym < full ? 3 * nsym : full;
    if (full <= ((size_t)1 << tbmax) && full <= 4 * need) { *direct = 1; *tb = 0; return full; }
    int t = 10;
    while (t < tbmax && ((size_t)1 << t) < need) t++;
    *direct = 0; *tb = t;
    return (size_t)1 << t;
}

static size_t mem_estimate(size_t nsym, int tbmax, int mm_bits)
{
    int ord[MAXORD], d, tb;
    int n = choose_orders(nsym, ord);
    size_t m = nsym + ((size_t)4 << mm_bits) + ((size_t)2 << 20);
    for (int i = 0; i < n; i++) m += order_slots(ord[i], nsym, tbmax, &d, &tb) * sizeof(slot_t);
    return m;
}

static int fit_memory(size_t nsym, size_t limit, int *tbmax, int *mm_bits)
{
    int tm = 28, mb = clog2(nsym);
    if (mb < 10) mb = 10;
    if (mb > 28) mb = 28;
    while (mem_estimate(nsym, tm, mb) > limit) {
        if (mb >= tm && mb > 10) mb--;
        else if (tm > 12) tm--;
        else return 0;
    }
    *tbmax = tm; *mm_bits = mb;
    return 1;
}

static void model_alloc(size_t nsym, int tbmax, int mm_bits)
{
    int ord[MAXORD];
    nord = choose_orders(nsym, ord);
    for (int i = 0; i < nord; i++) {
        ord_t *o = &O[i];
        o->k = ord[i];
        o->nslots = order_slots(o->k, nsym, tbmax, &o->direct, &o->tb);
        o->t = calloc(o->nslots, sizeof(slot_t));
        if (!o->t) { fprintf(stderr, "nincs eleg memoria\n"); exit(1); }
    }
    mmb = mm_bits;
    mm_tab = calloc((size_t)1 << mmb, sizeof(uint32_t));
    W = malloc((size_t)ND * 4 * MAXIN * sizeof(int32_t));
    if (!mm_tab || !W) { fprintf(stderr, "nincs eleg memoria\n"); exit(1); }
    for (int i = 0; i < ND * 4 * MAXIN; i++) W[i] = 19661;      /* ~0,3 */
    for (int s = 0; s < ND * 4; s++) W[s * MAXIN + nord + 1] = 0; /* bias */
    memset(mm_conf, 0, sizeof mm_conf);
    mm_ptr = 0; mm_len = 0; mm_on = 0; mm_miss = 0; pos = 0;
}

static void model_free(void)
{
    for (int i = 0; i < nord; i++) free(O[i].t);
    free(mm_tab); free(W);
}

static void begin_symbol(void)
{
    uint64_t v = 0;
    int j = 1;
    for (int i = 0; i < nord; i++) {
        while (j <= O[i].k) {
            uint64_t s = pos >= (size_t)j ? H[pos - j] : 7;
            v |= s << (3 * (j - 1));
            j++;
        }
        O[i].key = v;
    }
}

static int lenq(uint32_t l)
{
    if (l < 16) return (int)l;
    int b = 12 + ilog2z(l);
    return b > 31 ? 31 : b;
}

static void slot_update(slot_t *s, int bit)
{
    if (s->n == 0) s->p = 32768;
    int tgt = bit ? 65535 : 0;
    s->p = (uint16_t)((int)s->p + (int)(((int64_t)(tgt - (int)s->p) * rt[s->n]) / 65536));
    if (s->n < LIM) s->n++;
}

/* 4-utas vodor: 4 szomszedos slot (16 bajt), ellenorzo bajt szerint keres;
 * ha nincs talalat, a legkevesebb megfigyelesu (legkisebb n) slotot cserelj. */
static slot_t *bucket_find(slot_t *t, uint64_t h, int tb)
{
    size_t base = (size_t)(h >> (64 - tb)) & ~(size_t)3;
    uint8_t c = (uint8_t)(((h >> 28) & 0xFF) | 1);
    slot_t *b = &t[base], *v = b;
    for (int i = 0; i < 4; i++) {
        if (b[i].chk == c) return &b[i];
        if (b[i].n < v->n) v = &b[i];
    }
    v->chk = c; v->p = 0; v->n = 0;
    return v;
}

/* P(bit=1) 12 biten a d-edik dontesre */
static int predict(int d)
{
    nin = 0;
    for (int i = 0; i < nord; i++) {
        ord_t *o = &O[i];
        slot_t *s;
        if (o->direct) {
            s = &o->t[o->key * ND + (uint64_t)d];
        } else {
            uint64_t h = (o->key * 8 + (uint64_t)d + 1) * 0x9E3779B97F4A7C15ULL;
            s = bucket_find(o->t, h, o->tb);
        }
        o->cur = s;
        x[nin++] = s->n ? stretch_t[s->p >> 4] : 0;
    }
    int ms = 0;
    mm_e = -1; mm_cslot = NULL;
    if (mm_on) {
        int e = ebit[H[mm_ptr]][d];
        if (e >= 0) {
            mm_e = e;
            mm_cslot = &mm_conf[mm_miss ? 32 + (mm_len < 15 ? (int)mm_len : 15) : lenq(mm_len)];
            int st = mm_cslot->n ? stretch_t[mm_cslot->p >> 4] : 0;
            x[nin++] = e ? st : -st;
            ms = mm_miss ? 1 : mm_len < 32 ? 2 : 3;
        } else x[nin++] = 0;
    } else x[nin++] = 0;
    x[nin++] = 256;
    wcur = &W[(size_t)(d * 4 + ms) * MAXIN];
    int64_t dot = 0;
    for (int i = 0; i < nin; i++) dot += (int64_t)wcur[i] * x[i];
    int p = squash((int)(dot >> 16));
    pr = p < 1 ? 1 : p > 4095 ? 4095 : p;
    return pr;
}

static void update(int bit)
{
    int err = (bit << 12) - pr;
    for (int i = 0; i < nin; i++) {
        int32_t w = wcur[i] + ((x[i] * err + 512) >> 10);
        wcur[i] = w > WMAX ? WMAX : w < -WMAX ? -WMAX : w;
    }
    for (int i = 0; i < nord; i++) slot_update(O[i].cur, bit);
    if (mm_cslot) slot_update(mm_cslot, bit == mm_e);
}

/* a szimbolum (H[pos]) kesz: match modell frissitese, pos++ */
static void end_symbol(void)
{
    uint8_t s = H[pos];
    pos++;
    if (mm_on) {
        if (H[mm_ptr] == s) {
            if (mm_len < 65535) mm_len++;
            if (mm_len >= 16) mm_miss = 0;
        } else {
            mm_len = 0;
            if (++mm_miss > 8) mm_on = 0;
        }
        mm_ptr++;
    }
    if (pos >= MINLEN) {
        uint64_t v = 0;
        for (int j = 1; j <= MINLEN; j++) v |= (uint64_t)H[pos - j] << (3 * (j - 1));
        size_t h = (size_t)((v * 0x9E3779B97F4A7C15ULL) >> (64 - mmb));
        if (!mm_on || mm_len < MINLEN) {
            size_t cand = mm_tab[h];
            if (cand > 0 && cand != mm_ptr) {
                size_t l = 0;
                while (l < 65535 && l < cand && H[cand - 1 - l] == H[pos - 1 - l]) l++;
                if (l >= MINLEN) { mm_ptr = cand; mm_len = (uint32_t)l; mm_on = 1; mm_miss = 0; }
            }
        }
        mm_tab[h] = (uint32_t)pos;
    }
}

/* ------------------------------------------------------------ range coder */
static FILE *fi, *fo;
static uint32_t x1, x2, xr;

static void rc_enc_init(void) { x1 = 0; x2 = 0xFFFFFFFFu; }
static void rc_enc(int bit, int p)
{
    uint32_t xmid = x1 + ((x2 - x1) >> 12) * (uint32_t)p;
    if (bit) x2 = xmid; else x1 = xmid + 1;
    while (((x1 ^ x2) & 0xFF000000u) == 0) {
        fputc((int)(x2 >> 24), fo);
        x1 <<= 8; x2 = (x2 << 8) | 255;
    }
}
static void rc_flush(void)
{
    fputc((int)(x1 >> 24), fo); fputc((int)((x1 >> 16) & 255), fo);
    fputc((int)((x1 >> 8) & 255), fo); fputc((int)(x1 & 255), fo);
}
static int getbyte(void) { int c = fgetc(fi); return c == EOF ? 0 : c; }
static void rc_dec_init(void)
{
    x1 = 0; x2 = 0xFFFFFFFFu; xr = 0;
    for (int i = 0; i < 4; i++) xr = (xr << 8) | (uint32_t)getbyte();
}
static int rc_dec(int p)
{
    uint32_t xmid = x1 + ((x2 - x1) >> 12) * (uint32_t)p;
    int bit = xr <= xmid;
    if (bit) x2 = xmid; else x1 = xmid + 1;
    while (((x1 ^ x2) & 0xFF000000u) == 0) {
        x1 <<= 8; x2 = (x2 << 8) | 255;
        xr = (xr << 8) | (uint32_t)getbyte();
    }
    return bit;
}

/* ------------------------------------------------------------------ blokk */
static void put_varint(uint64_t v)
{
    while (v >= 128) { fputc((int)(v & 127) | 128, fo); v >>= 7; }
    fputc((int)v, fo);
}
static int get_varint(uint64_t *v)
{
    uint64_t r = 0; int sh = 0, c;
    while ((c = fgetc(fi)) != EOF) {
        r |= (uint64_t)(c & 127) << sh;
        if (!(c & 128)) { *v = r; return 1; }
        sh += 7;
        if (sh > 63) return 0;
    }
    return 0;
}

static void encode_block(size_t n, size_t limit)
{
    int tbmax, mm_bits;
    if (!fit_memory(n, limit, &tbmax, &mm_bits)) { fprintf(stderr, "a memoriakeret tul kicsi\n"); exit(1); }
    put_varint(n); fputc(tbmax, fo); fputc(mm_bits, fo);
    model_alloc(n, tbmax, mm_bits);
    rc_enc_init();
    for (size_t i = 0; i < n; i++) {
        int s = H[pos], d = root_dec;
        begin_symbol();
        for (;;) {
            int bit = ebit[s][d];
            rc_enc(bit, predict(d));
            update(bit);
            int nx = nxt[d][bit];
            if (nx < 0) break;
            d = nx;
        }
        end_symbol();
    }
    rc_flush();
    model_free();
}

static void decode_block(size_t n, int tbmax, int mm_bits)
{
    model_alloc(n, tbmax, mm_bits);
    rc_dec_init();
    for (size_t i = 0; i < n; i++) {
        int d = root_dec, s;
        begin_symbol();
        for (;;) {
            int bit = rc_dec(predict(d));
            update(bit);
            int nx = nxt[d][bit];
            if (nx < 0) { s = -nx - 1; break; }
            d = nx;
        }
        H[pos] = (uint8_t)s;
        end_symbol();
    }
    model_free();
}

static int usage(const char *me)
{
    fprintf(stderr, "hasznalat:\n"
                    "  %s c [-b MINTA] be ki   tomorites (blokkmeret mintakban, alap %u)\n"
                    "  %s d be ki              kitomorites\n", me, (unsigned)BLOCK_DEFAULT, me);
    return 2;
}

int main(int argc, char **argv)
{
    if (argc < 4 || (argv[1][0] != 'c' && argv[1][0] != 'd') || argv[1][1]) return usage(argv[0]);
    char mode = argv[1][0];
    size_t block = BLOCK_DEFAULT, limit = (size_t)MEM_LIMIT_MB << 20;
    int fn = 2;
    if (mode == 'c' && argc == 6 && strcmp(argv[2], "-b") == 0) {
        block = (size_t)strtoull(argv[3], NULL, 10);
        fn = 4;
    } else if (argc != 4) return usage(argv[0]);
    if (block == 0 || block > 0xFFFFFFF0u) { fprintf(stderr, "rossz blokkmeret\n"); return 2; }
    fi = fopen(argv[fn], "rb");
    fo = fopen(argv[fn + 1], "wb");
    if (!fi || !fo) { perror("fajl"); return 1; }
    setvbuf(fi, NULL, _IOFBF, 1 << 20);
    setvbuf(fo, NULL, _IOFBF, 1 << 20);
    trie_build();
    tables_init();

    if (mode == 'c') {
        fwrite("MYM1", 1, 4, fo);
        H = malloc(block);
        if (!H) { fprintf(stderr, "nincs eleg memoria\n"); return 1; }
        size_t off = 0, n;
        while ((n = fread(H, 1, block, fi)) > 0) {
            for (size_t i = 0; i < n; i++)
                if (H[i] >= NSYM) { fprintf(stderr, "ervenytelen minta (%u) a %zu. bajton\n", H[i], off + i); return 1; }
            encode_block(n, limit);
            off += n;
        }
        put_varint(0);
    } else {
        char mg[4];
        if (fread(mg, 1, 4, fi) != 4 || memcmp(mg, "MYM1", 4)) { fprintf(stderr, "nem MYM1 fajl\n"); return 1; }
        uint64_t n;
        while (get_varint(&n) && n > 0) {
            int tb = getbyte(), mb = getbyte();
            if (n > 0xFFFFFFF0u || mb < 10 || mb > 28 || tb < 12 || tb > 28) { fprintf(stderr, "serult fejlec\n"); return 1; }
            H = malloc((size_t)n);
            if (!H) { fprintf(stderr, "nincs eleg memoria\n"); return 1; }
            decode_block((size_t)n, tb, mb);
            fwrite(H, 1, (size_t)n, fo);
            free(H);
        }
    }
    fclose(fo); fclose(fi);
    return 0;
}

/*
MYMAR IMPLEMENTÁCIÓS RÉSZLETEK
Áttekintés
----------
Egyfájlos C99 tömörítő 7 szimbólumos (0..6) sorozatokhoz.
Felépítés: Trie → Context Mixing + Match modell → Range Coder
Blokkonként teljesen független modell (nincs állapotátvitel).
1. Trie (szimbólum → bites út)
-----------------------------
Szimbólumok fix bitstringjei:
  0 : 00000000   (8 bit)
  1 : 10000000   (8 bit)
  2 : 01000000   (8 bit)
  3 : 1001       (4 bit)
  4 : 00100000   (8 bit)
  5 : 01001      (5 bit)
  6 : 10001      (5 bit)
Fontos táblák:
  nxt[ND][2]     - döntési csúcsból 0/1 bitre következő csúcs vagy levél
  ebit[NSYM][ND] - adott szimbólum melyik bitet adja a döntésnél (-1 ha nem érinti)
  root_dec       - gyökér döntési csúcs
  ND = 6         - döntési csúcsok száma
A kódoló és dekódoló ugyanazon a trie-n megy végig bitenként.
2. Context Mixing modell
------------------------
2.1 Rendek (Orders)
  Alap: 1, 2, 3, 4, 5
  +6  ha nsym >= 2^18
  +8  ha nsym >= 2^23
  +10 ha nsym >= 2^28
2.2 Tábla típusa (direct vs hash)
  full = ND * 8^k
  ha full <= 2^tbmax és full <= 4*need → direct tábla
  egyébként hash:
    h   = (key * 8 + d + 1) * 0x9E3779B97F4A7C15ULL
    idx = h >> (64 - tb)
    chk = ((h >> 28) & 0xFF) | 1          // soha nem 0
  4-utas ütközéskezelés, kisebb n-ű slot cseréje.
2.3 Slot frissítés (adaptív valószínűség)
  if (n == 0) p = 32768;
  tgt = bit ? 65535 : 0;
  p += (tgt - p) * rt[n] / 65536;
  if (n < 255) n++;
  ahol rt[n] = 131072 / (2*n + 3)
2.4 Predikció
  - Minden rendből: x[i] = stretch(s->p >> 4)
  - Match modell (ha aktív): x[] = ±stretch(match_p)
  - Bias: x[] = 256
  - Keverés: dot = Σ w[i] * x[i]
  - p = squash(dot >> 16)   // eredmény 1..4095 közé szorítva
2.5 Súlyfrissítés
  err = (bit << 12) - pr;
  w[i] += (x[i] * err + 512) >> 10;
  Nincs csillapítás, nincs clamp (int32_t).
3. Match modell
---------------
MINLEN = 6
mm_len maximuma = 65535
Működés (end_symbol):
  Ha mm_on:
    ha H[mm_ptr] == aktuális szimbólum → mm_len++, mm_miss reset ha >=16
    különben → mm_len=0, mm_miss++, ha mm_miss > 8 → mm_on=0
    mm_ptr++
  Új match keresése (ha pos >= MINLEN):
    hash az utolsó 6 szimbólumra
    ha talál >= MINLEN hosszú egyezést → mm_on=1, mm_len beállítva
mm_conf[64] tábla:
  0..31  - jó match (hossz szerint)
  32..47 - miss állapot
4. Range Coder
--------------
Klasszikus 32-bites range coder:
  xmid = x1 + ((x2 - x1) >> 12) * p
  if (bit) x2 = xmid; else x1 = xmid + 1;
  Normalizálás:
  while ((x1 ^ x2) & 0xFF000000) == 0:
      kiír/beolvas 1 bájtot
      x1 <<= 8;  x2 = (x2 << 😎 | 255;
5. Fájlformátum
---------------
"MYM1"
ismétlés:
  varint nsym          // blokk hossza (0 = fájl vége)
  u8    tbmax          // hash tábla max log2 mérete
  u8    mmb            // match hash log2 mérete
  range-coder stream
A tbmax és mmb értékeket a kódoló a fit_memory() segítségével
választja ki (4 GB-os modellkeret). A dekódoló ugyanezekkel
építi fel a modellt.
6. Memóriakezelés
-----------------
fit_memory(nsym, limit=4GB):
  tbmax = 28-tól lefelé
  mmb   = clog2(nsym) korlátozva 10..28 közé
  amíg mem_estimate > limit:
      először mmb-t, aztán tbmax-ot csökkent
Nagy fogyasztók nagy blokknál:
  - order-10 hash tábla (\~1 GB)
  - mm_tab match tábla (\~1 GB)
  - H[] bemeneti blokk
7. Fontosabb konstansok
-----------------------
NSYM           = 7
ND             = 6
MAXORD         = 10
MINLEN         = 6
LIM            = 255
BLOCK_DEFAULT  ≈ 1.05 MB
MEM_LIMIT_MB   = 4096
Megjegyzések
------------
- Csak 0..6 értékű bájtokat fogad el.
- A súlyok elméletileg korlátlanul nőhetnek (nincs decay).
- 2-utas hash: extrém ütközésnél kontextusok elveszhetnek
  (a kimenet ettől még helyes marad).
- 256 MB-os blokkméret gyakorlatban stabil és ajánlott. 
*/