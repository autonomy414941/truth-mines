/* Nullstellensatz witnesses for 3-choosability of a graph H with at most 20 vertices.
   Build: gcc -O2 -o choosability_witnesses choosability_witnesses.c
   Input (stdin): m e, then e pairs u v with 0 <= u < v < m.
   A witness (I, d): I nonempty independent, d an exponent vector on H - I with d_v <= 2 and a nonzero
   coefficient of x^d in prod_{uv in E(H-I)} (x_u - x_v).  It rules out every colour class S with I inside S
   and d_v <= 1 on N(I) & S.  Output: "admissible <masks>" (sets not ruled out) and greedy witness lines
   "witness I d_0 .. d_{m-1}" (d_v = 0 printed for v in I).  Exponents are capped at 2 during expansion. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int m, ne, eu[200], ev[200];
static uint32_t nb[32];

typedef struct { uint32_t I, cap; uint8_t d[32]; } Cand;
static Cand *cand; static int ncand, capcand;

static void add_cand(uint32_t I, uint32_t cap, const uint8_t *d) {
    if (ncand == capcand) { capcand = capcand ? 2 * capcand : 1024; cand = realloc(cand, capcand * sizeof(Cand)); }
    cand[ncand].I = I; cand[ncand].cap = cap; memcpy(cand[ncand].d, d, 32); ncand++;
}

static void process(uint32_t I) {
    int vs[32], pos[32], k = 0;
    for (int v = 0; v < m; v++) { pos[v] = -1; if (!(I >> v & 1)) { pos[v] = k; vs[k++] = v; } }
    uint64_t size = 1; uint64_t pw[32];
    for (int i = 0; i < k; i++) { pw[i] = size; size *= 3; }
    int64_t *a = calloc(size, sizeof(int64_t)), *b = calloc(size, sizeof(int64_t));
    if (!a || !b) { fprintf(stderr, "out of memory\n"); exit(1); }
    a[0] = 1;
    uint64_t maxidx = 0; /* indices above maxidx are zero */
    for (int e = 0; e < ne; e++) {
        if ((I >> eu[e] & 1) || (I >> ev[e] & 1)) continue;
        uint64_t pu = pw[pos[eu[e]]], pv = pw[pos[ev[e]]];
        uint64_t top = maxidx + 2 * (pu > pv ? pu : pv); if (top >= size) top = size - 1;
        memset(b, 0, (top + 1) * sizeof(int64_t));
        for (uint64_t x = 0; x <= maxidx; x++) {
            int64_t c = a[x]; if (!c) continue;
            if ((x / pu) % 3 < 2) b[x + pu] += c;
            if ((x / pv) % 3 < 2) b[x + pv] -= c;
        }
        maxidx = top; while (maxidx && !b[maxidx]) maxidx--;
        int64_t *t = a; a = b; b = t;
    }
    uint32_t NI = 0;
    for (int v = 0; v < m; v++) if (I >> v & 1) NI |= nb[v];
    NI &= ~I;
    /* one representative d per cap mask; keep minimal caps */
    int nN = 0, nidx[32];
    for (int v = 0; v < m; v++) if (NI >> v & 1) nidx[nN++] = v;
    int64_t *rep = malloc(sizeof(int64_t) << nN);
    for (uint64_t c = 0; c < (1ull << nN); c++) rep[c] = -1;
    for (uint64_t x = 0; x <= maxidx; x++) {
        if (!a[x]) continue;
        uint64_t c = 0, y = x;
        int dig[32];
        for (int i = 0; i < k; i++) { dig[i] = y % 3; y /= 3; }
        for (int j = 0; j < nN; j++) if (dig[pos[nidx[j]]] == 2) c |= 1ull << j;
        if (rep[c] < 0) rep[c] = (int64_t)x;
    }
    for (uint64_t c = 0; c < (1ull << nN); c++) {
        if (rep[c] < 0) continue;
        int minimal = 1;
        for (uint64_t o = c; o && minimal; o = (o - 1) & c) if (o != c && rep[o] >= 0) minimal = 0;
        if (c && minimal && rep[0] >= 0) minimal = 0;
        if (!minimal) continue;
        uint8_t d[32]; memset(d, 0, 32);
        uint64_t y = (uint64_t)rep[c];
        for (int i = 0; i < k; i++) { d[vs[i]] = y % 3; y /= 3; }
        uint32_t cap = 0;
        for (int j = 0; j < nN; j++) if (c >> j & 1) cap |= 1u << nidx[j];
        add_cand(I, cap, d);
    }
    free(rep); free(a); free(b);
}

int main(void) {
    if (scanf("%d %d", &m, &ne) != 2 || m < 1 || m > 20 || ne < 0 || ne > 200) { fprintf(stderr, "bad input\n"); return 1; }
    for (int e = 0; e < ne; e++) {
        if (scanf("%d %d", &eu[e], &ev[e]) != 2 || eu[e] < 0 || eu[e] >= ev[e] || ev[e] >= m) { fprintf(stderr, "bad edge\n"); return 1; }
        nb[eu[e]] |= 1u << ev[e]; nb[ev[e]] |= 1u << eu[e];
    }
    uint32_t full = (1u << m) - 1;
    int nind = 0;
    for (uint32_t I = 1; I <= full; I++) {
        int ok = 1;
        for (int v = 0; v < m && ok; v++) if ((I >> v & 1) && (nb[v] & I)) ok = 0;
        if (!ok) continue;
        nind++;
        process(I);
    }
    fprintf(stderr, "independent sets %d, candidate witnesses %d\n", nind, ncand);
    /* greedy cover: for each set S in increasing order, use a chosen witness if one rules it out, else the
       first candidate (smallest I, then smallest cap) that does */
    int *chosen = malloc(sizeof(int) * ncand); int nch = 0;
    uint32_t *adm = malloc(sizeof(uint32_t) * ((size_t)full + 1)); int nadm = 0;
    for (uint32_t S = 1; S <= full; S++) {
        int found = -1;
        for (int i = 0; i < nch && found < 0; i++) {
            Cand *w = &cand[chosen[i]];
            if (!(w->I & ~S) && !(w->cap & S)) found = chosen[i];
        }
        if (found < 0) {
            for (int i = 0; i < ncand; i++) {
                Cand *w = &cand[i];
                if (!(w->I & ~S) && !(w->cap & S)) { found = i; chosen[nch++] = i; break; }
            }
        }
        if (found < 0) adm[nadm++] = S;
    }
    printf("admissible");
    for (int i = 0; i < nadm; i++) printf(" %u", adm[i]);
    printf("\n");
    for (int i = 0; i < nch; i++) {
        Cand *w = &cand[chosen[i]];
        printf("witness %u", w->I);
        for (int v = 0; v < m; v++) printf(" %d", w->d[v]);
        printf("\n");
    }
    fprintf(stderr, "admissible %d, witnesses %d\n", nadm, nch);
    return 0;
}
