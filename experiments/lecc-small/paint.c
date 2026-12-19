/* Exact k-paintability (online list colouring) of a small graph H.
 *
 * State: for each vertex v, tokens t_v in {0..k}; t_v = 0 means coloured
 * (removed).  Lister marks a nonempty set M of uncoloured vertices; each marked
 * vertex spends a token; Painter colours an independent I subset of M (WLOG
 * maximal in H[M], and containing every marked vertex with one token left).
 * Painter loses if an uncoloured vertex runs out of tokens.
 *
 * Reductions (both sound for Painter):
 *  - a vertex with t_v > deg in the uncoloured graph is removed (it can always
 *    be coloured: each uncoloured round of v needs a neighbour coloured in
 *    that round, by maximality of I);
 *  - the game splits over connected components of the uncoloured graph.
 *
 * Input (stdin): N k, then N lines of adjacency bitmasks (decimal).
 * Output: PAINTABLE or NOT_PAINTABLE.  With k = 0 the remaining input is a list
 * of states (per-vertex token counts, TB bits each) answered one per line;
 * the value 2^64-1 makes it print END and flush (round marker); 2^64-2 followed
 * by n sets the budget to n.  With the
 * environment variable PAINT_BUDGET=n a query examining more than n Lister
 * moves prints 2.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int N, K;
static uint32_t adj[32];

/* state encoding: TB bits per vertex (K < 2^TB, N * TB <= 64) */
#ifndef TB
#define TB 2
#endif
#define TMASK ((1ULL << TB) - 1)
typedef uint64_t st_t;

/* hash memo */
#define HBITS 26
static st_t *hkey;
static uint8_t *hval;
static uint64_t hcount = 0;

static inline uint64_t hsh(st_t s) {
    s ^= s >> 33; s *= 0xff51afd7ed558ccdULL; s ^= s >> 33; s *= 0xc4ceb9fe1a85ec53ULL; s ^= s >> 33;
    return s;
}
static int hget(st_t s) {
    uint64_t i = hsh(s) & ((1ULL << HBITS) - 1);
    while (hval[i]) { if (hkey[i] == s) return hval[i]; i = (i + 1) & ((1ULL << HBITS) - 1); }
    return 0;
}
static void hput(st_t s, int v) {
    uint64_t i = hsh(s) & ((1ULL << HBITS) - 1);
    while (hval[i]) { if (hkey[i] == s) { hval[i] = v; return; } i = (i + 1) & ((1ULL << HBITS) - 1); }
    hkey[i] = s; hval[i] = v; hcount++;
    if (hcount > (1ULL << HBITS) * 0.7) { fprintf(stderr, "hash full\n"); exit(2); }
}

static inline int tok(st_t s, int v) { return (s >> (TB * v)) & TMASK; }
static inline st_t settok(st_t s, int v, int t) { return (s & ~(TMASK << (TB * v))) | ((st_t)t << (TB * v)); }

static uint32_t alive(st_t s) {
    uint32_t a = 0;
    for (int v = 0; v < N; v++) if (tok(s, v)) a |= 1u << v;
    return a;
}

/* apply removal reduction until fixpoint */
static st_t reduce(st_t s) {
    int changed = 1;
    while (changed) {
        changed = 0;
        uint32_t a = alive(s);
        for (int v = 0; v < N; v++) if (a >> v & 1) {
            int d = __builtin_popcount(adj[v] & a);
            if (tok(s, v) > d) { s = settok(s, v, 0); a &= ~(1u << v); changed = 1; }
        }
    }
    return s;
}

static int win(st_t s);

/* optional per-query budget on Lister moves examined (batch mode); when it runs
 * out the query is answered as unknown (2) and no unfinished state is stored */
static uint64_t budget = 0, spent = 0;
static int aborted = 0;

/* enumerate maximal independent sets I of H[M] with I containing F (forced) */
static int painter_resp(st_t s, uint32_t M, uint32_t F, uint32_t cand, uint32_t I) {
    /* cand: vertices of M still undecided and not adjacent to I */
    if (!cand) {
        /* check maximality within M: every v in M\I has a neighbour in I */
        uint32_t rest = M & ~I;
        for (uint32_t r = rest; r; r &= r - 1) {
            int v = __builtin_ctz(r);
            if (!(adj[v] & I)) return 0;
        }
        if ((F & I) != F) return 0;
        /* successor state */
        st_t t = s;
        for (uint32_t r = I; r; r &= r - 1) t = settok(t, __builtin_ctz(r), 0);
        for (uint32_t r = rest; r; r &= r - 1) {
            int v = __builtin_ctz(r);
            int x = tok(t, v) - 1;
            if (x <= 0) return 0;
            t = settok(t, v, x);
        }
        return win(t);
    }
    int v = __builtin_ctz(cand);
    uint32_t c2 = cand & ~(1u << v);
    /* include v */
    if (painter_resp(s, M, F, c2 & ~adj[v], I | (1u << v))) return 1;
    /* exclude v (not allowed if forced) */
    if (!(F >> v & 1)) {
        if (painter_resp(s, M, F, c2, I)) return 1;
    }
    return 0;
}

static int win_conn(st_t s) {
    /* s: reduced, connected alive set, nonempty */
    int m = hget(s);
    if (m) return m == 1;
    if (aborted) return 0;
    uint32_t a = alive(s);
    /* Lister moves: all nonempty M subset of a */
    int res = 1;
    for (uint32_t M = a; M; M = (M - 1) & a) {
        if (budget && ++spent > budget) { aborted = 1; return 0; }
        uint32_t F = 0;
        for (uint32_t r = M; r; r &= r - 1) { int v = __builtin_ctz(r); if (tok(s, v) == 1) F |= 1u << v; }
        /* forced set must be independent */
        int ok = 1;
        for (uint32_t r = F; r; r &= r - 1) { int v = __builtin_ctz(r); if (adj[v] & F) { ok = 0; break; } }
        if (!ok) { res = 0; break; }
        uint32_t cand = M & ~F;
        for (uint32_t r = F; r; r &= r - 1) cand &= ~adj[__builtin_ctz(r)];
        if (!painter_resp(s, M, F, cand, F)) { res = 0; break; }
    }
    if (aborted) return 0;
    hput(s, res ? 1 : 2);
    return res;
}

static int win(st_t s) {
    s = reduce(s);
    uint32_t a = alive(s);
    if (!a) return 1;
    /* components */
    while (a) {
        uint32_t comp = a & -a, frontier = comp;
        while (frontier) {
            int v = __builtin_ctz(frontier); frontier &= frontier - 1;
            uint32_t nb = adj[v] & a & ~comp;
            comp |= nb; frontier |= nb;
        }
        st_t sc = 0;
        for (uint32_t r = comp; r; r &= r - 1) { int v = __builtin_ctz(r); sc = settok(sc, v, tok(s, v)); }
        if (!win_conn(sc)) return 0;
        a &= ~comp;
    }
    return 1;
}

int main(void) {
    if (scanf("%d %d", &N, &K) != 2) return 1;
    for (int i = 0; i < N; i++) { unsigned x; if (scanf("%u", &x) != 1) return 1; adj[i] = x; }
    hkey = malloc(sizeof(st_t) << HBITS); hval = calloc(1ULL << HBITS, 1);
    { const char *b = getenv("PAINT_BUDGET"); if (b) budget = strtoull(b, 0, 10); }
    if (K == 0) {
        /* batch mode: each further input value is a state (TB bits per vertex);
         * print 1 if Painter wins from it, else 0.  The memo is shared. */
        unsigned long long q;
        while (scanf("%llu", &q) == 1) {
            if (q == ~0ULL) { printf("END\n"); fflush(stdout); continue; }  /* round marker */
            if (q == ~0ULL - 1) {  /* budget change: next value is the new budget */
                unsigned long long b; if (scanf("%llu", &b) != 1) return 1; budget = b; continue;
            }
            spent = 0; aborted = 0;
            int r = win((st_t)q);
            printf("%d\n", aborted ? 2 : r);
        }
        fprintf(stderr, "states=%llu\n", (unsigned long long)hcount);
        return 0;
    }
    st_t s = 0;
    for (int v = 0; v < N; v++) s = settok(s, v, K);
    int r = win(s);
    printf("%s states=%llu\n", r ? "PAINTABLE" : "NOT_PAINTABLE", (unsigned long long)hcount);
    return 0;
}
