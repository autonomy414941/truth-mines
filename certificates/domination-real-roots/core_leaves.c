/*
 * Domination polynomials of graphs built from a core graph C on r vertices
 * by attaching m_v pendant vertices at each vertex v of C, for every vector
 * m in {0, ..., M}^r.  Every connected graph of order at least three arises
 * from its own non-leaf vertices this way.
 *
 * A set S of the graph meets the core in a set R.  A core vertex v outside
 * R with m_v >= 1 forces its m_v leaves into S and is dominated by them; a
 * core vertex outside R with m_v = 0 needs a neighbour in R.  The leaves of
 * a vertex in R are free.  Hence, with m(R) the sum of m_v over R and
 * |m| the sum over all of C,
 *   D(G,x) = sum over valid R of x^{|R| + |m| - m(R)} (1+x)^{m(R)},
 * where R is valid when every core vertex outside N_C[R] has m_v >= 1.
 *
 * Usage: core_leaves M [-a] < graph6 lines of connected cores
 * For each (C, m) whose polynomial passes Newton's inequalities:
 *   - a polynomial x^a (x+2)^b (x^2+3x+1)^c has only real roots; the line is
 *     printed with the tag NOT_SUNLIKE when the graph is not sunlike;
 *   - any other polynomial is printed once, tagged OTHER, with the first
 *     (C, m) that has it.
 * With -a, every (C, m) is printed with the tag ALL and the sunlike flag.
 * Lines: <tag> <coefficients> | <graph6 of C> <m_1 ... m_r> [| <sunlike>]
 * A summary goes to stderr.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXR 12
#define MAXDEG 64

static int parse_graph6(const char *s, int *n, uint32_t adj[MAXR]) {
    const unsigned char *p = (const unsigned char *)s;
    if (*p < 63 || *p > 125) return -1;
    int m = *p++ - 63;
    if (m > MAXR) return -1;
    *n = m;
    for (int i = 0; i < m; i++) adj[i] = 0;
    int bit = 6, val = 0;
    for (int j = 1; j < m; j++) {
        for (int i = 0; i < j; i++) {
            if (bit == 6) {
                if (*p < 63) return -1;
                val = *p++ - 63;
                bit = 0;
            }
            if ((val >> (5 - bit)) & 1) {
                adj[i] |= 1u << j;
                adj[j] |= 1u << i;
            }
            bit++;
        }
    }
    return 0;
}

static int newton_ok(const __int128 *c, int deg) {
    int g = 0;
    while (g <= deg && c[g] == 0) g++;
    const __int128 *a = c + g;
    int e = deg - g;
    for (int k = 1; k <= e - 1; k++) {
        /* a_k^2 k (e-k) >= a_{k-1} a_{k+1} (k+1) (e-k+1) in long double, with a
         * tolerance so that rounding never rejects a polynomial with real roots */
        long double lhs = (long double)a[k] * (long double)a[k] * k * (e - k);
        long double rhs = (long double)a[k - 1] * (long double)a[k + 1] * (k + 1) * (e - k + 1);
        if (lhs < rhs * (1 - 1e-15L)) return 0;
    }
    return 1;
}

static int sunlike_form(const __int128 *c, int deg) {
    __int128 q[MAXDEG + 2], r[MAXDEG + 2], w[MAXDEG + 2];
    int g = 0;
    while (g <= deg && c[g] == 0) g++;
    int e = deg - g;
    if (e < 0) return 0;
    for (int k = 0; k <= e; k++) q[k] = c[g + k];
    for (;;) {
        if (e == 0) return q[0] == 1;
        __int128 carry = 0;
        for (int k = e; k >= 1; k--) { r[k - 1] = q[k] + carry; carry = -2 * r[k - 1]; }
        if (q[0] + carry == 0) {
            e--;
            for (int k = 0; k <= e; k++) q[k] = r[k];
            continue;
        }
        if (e < 2) return 0;
        for (int k = 0; k <= e; k++) w[k] = q[k];
        for (int k = e; k >= 2; k--) {
            __int128 t = w[k];
            r[k - 2] = t;
            w[k] -= t;
            w[k - 1] -= 3 * t;
            w[k - 2] -= t;
        }
        if (w[0] != 0 || w[1] != 0) return 0;
        e -= 2;
        for (int k = 0; k <= e; k++) q[k] = r[k];
    }
}

/* Set of coefficient vectors of one width (the largest order plus one). */
static int64_t *store;
static uint32_t *slots;
static size_t nslots, nstored, width;

static uint64_t hash_vec(const int64_t *c) {
    uint64_t h = 1469598103934665603ull;
    for (size_t k = 0; k < width; k++) { h ^= (uint64_t)c[k]; h *= 1099511628211ull; }
    return h;
}

static void grow(void) {
    size_t old = nslots;
    uint32_t *olds = slots;
    nslots = old ? old * 2 : (1u << 16);
    slots = calloc(nslots, sizeof *slots);
    store = realloc(store, (nslots / 2 + 1) * width * sizeof *store);
    if (!slots || !store) { fprintf(stderr, "out of memory\n"); exit(1); }
    for (size_t i = 0; i < old; i++) {
        if (!olds[i]) continue;
        size_t j = hash_vec(store + (olds[i] - 1) * width) & (nslots - 1);
        while (slots[j]) j = (j + 1) & (nslots - 1);
        slots[j] = olds[i];
    }
    free(olds);
}

/* Insert the coefficients c[0..width-1]; return 1 when they were not in the set. */
static int insert_new(const __int128 *c) {
    int64_t v[MAXDEG + 2];
    for (size_t k = 0; k < width; k++) v[k] = (int64_t)c[k];
    if (2 * (nstored + 1) > nslots) grow();
    size_t j = hash_vec(v) & (nslots - 1);
    while (slots[j]) {
        if (memcmp(store + (slots[j] - 1) * width, v, width * sizeof *v) == 0) return 0;
        j = (j + 1) & (nslots - 1);
    }
    memcpy(store + nstored * width, v, width * sizeof *v);
    slots[j] = (uint32_t)++nstored;
    return 1;
}

static void print_int128(__int128 v) {
    char buf[48];
    int i = 47;
    buf[i] = 0;
    int neg = v < 0;
    unsigned __int128 u = neg ? -(unsigned __int128)v : (unsigned __int128)v;
    do { buf[--i] = (char)('0' + (int)(u % 10)); u /= 10; } while (u);
    if (neg) buf[--i] = '-';
    fputs(buf + i, stdout);
}

/* Sunlike: K_2, or every vertex of degree at least two carries one or two leaves. */
static int is_sunlike(int r, const uint32_t *adj, const int *m) {
    int n = r;
    for (int v = 0; v < r; v++) n += m[v];
    if (n == 2) return 1;
    int core_leaf[MAXR];
    for (int v = 0; v < r; v++) {
        int deg = __builtin_popcount(adj[v]) + m[v];
        core_leaf[v] = deg == 1;
    }
    for (int v = 0; v < r; v++) {
        if (core_leaf[v]) continue;
        int leaves = m[v];
        for (int w = 0; w < r; w++)
            if ((adj[v] >> w & 1) && core_leaf[w]) leaves++;
        if (leaves < 1 || leaves > 2) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: core_leaves M [-a]\n"); return 1; }
    int M = atoi(argv[1]);
    int print_all = argc > 2 && strcmp(argv[2], "-a") == 0;
    static char line[256];
    static uint32_t closed_of[1u << MAXR];
    static int msum[1u << MAXR];
    static __int128 binom[MAXDEG + 2][MAXDEG + 2];
    for (int i = 0; i <= MAXDEG + 1; i++) {
        binom[i][0] = 1;
        for (int j = 1; j <= i; j++) binom[i][j] = binom[i - 1][j - 1] + (j <= i - 1 ? binom[i - 1][j] : 0);
    }
    uint32_t adj[MAXR];
    long long cores = 0, graphs = 0, passed = 0, sunlike_form_graphs = 0, not_sunlike = 0;
    while (fgets(line, sizeof line, stdin)) {
        size_t len = strlen(line);
        while (len && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = 0;
        if (!len || line[0] == '>') continue;
        int r;
        if (parse_graph6(line, &r, adj)) { fprintf(stderr, "bad graph6: %s\n", line); return 1; }
        if (r * (M + 1) > MAXDEG || r * (M + 1) > 62) { fprintf(stderr, "order too large\n"); return 1; }
        if (width == 0) width = (size_t)r * (M + 1) + 1;
        if (width != (size_t)r * (M + 1) + 1) { fprintf(stderr, "mixed core orders\n"); return 1; }
        cores++;
        uint32_t full = (1u << r) - 1;
        closed_of[0] = 0;
        for (uint32_t R = 1; R <= full; R++) {
            int v = __builtin_ctz(R);
            closed_of[R] = closed_of[R & (R - 1)] | adj[v] | (1u << v);
        }
        int m[MAXR] = {0};
        for (;;) {
            uint32_t support = 0;
            int total = 0;
            for (int v = 0; v < r; v++) {
                if (m[v]) support |= 1u << v;
                total += m[v];
            }
            int n = r + total;
            if (n < 2) goto next;
            /* count[a][b]: valid R with |R| = a and m(R) = b */
            static long long count[MAXR + 1][MAXDEG + 1];
            for (int a = 0; a <= r; a++) memset(count[a], 0, (total + 1) * sizeof count[a][0]);
            msum[0] = 0;
            for (uint32_t R = 0; R <= full; R++) {
                if (R) msum[R] = msum[R & (R - 1)] + m[__builtin_ctz(R)];
                uint32_t undominated = full & ~closed_of[R];
                if (undominated & ~support) continue;
                count[__builtin_popcount(R)][msum[R]]++;
            }
            __int128 c[MAXDEG + 2];
            memset(c, 0, sizeof c);
            for (int a = 0; a <= r; a++) {
                for (int b = 0; b <= total; b++) {
                    if (!count[a][b]) continue;
                    int shift = a + total - b;
                    for (int j = 0; j <= b; j++) c[shift + j] += (__int128)count[a][b] * binom[b][j];
                }
            }
            graphs++;
            if (print_all) {
                printf("ALL");
                for (int k = 0; k <= n; k++) { putchar(' '); print_int128(c[k]); }
                printf(" | %s", line);
                for (int v = 0; v < r; v++) printf(" %d", m[v]);
                printf(" | %d\n", is_sunlike(r, adj, m));
            } else if (newton_ok(c, n)) {
                passed++;
                int show = 0;
                const char *tag = "";
                if (sunlike_form(c, n)) {
                    sunlike_form_graphs++;
                    if (!is_sunlike(r, adj, m)) { not_sunlike++; show = 1; tag = "NOT_SUNLIKE"; }
                } else if (insert_new(c)) {
                    show = 1;
                    tag = "OTHER";
                }
                if (show) {
                    printf("%s", tag);
                    for (int k = 0; k <= n; k++) { putchar(' '); print_int128(c[k]); }
                    printf(" | %s", line);
                    for (int v = 0; v < r; v++) printf(" %d", m[v]);
                    printf("\n");
                }
            }
        next:;
            int v = 0;
            while (v < r && m[v] == M) m[v++] = 0;
            if (v == r) break;
            m[v]++;
        }
    }
    fprintf(stderr, "cores %lld graphs %lld newton_passed %lld sunlike_form %lld not_sunlike %lld other_distinct %zu\n",
            cores, graphs, passed, sunlike_form_graphs, not_sunlike, nstored);
    return 0;
}
