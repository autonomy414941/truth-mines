/*
 * Domination polynomials of connected graphs with a leaf.
 *
 * Every connected graph G of order n >= 3 with a vertex of degree one is a
 * connected graph H of order n-1 with a pendant vertex l attached at some
 * vertex u.  For a set T of vertices of H:
 *   - if u is in T, the leaf is dominated and may be in S or not;
 *     T must dominate H;
 *   - if u is not in T, the leaf must be in S, it dominates u, and T must
 *     dominate every vertex of H other than u.
 * Hence D(G,x) = (1+x) A_u(x) + x B_u(x), where
 *   A_u = sum over dominating sets T of H with u in T,
 *   B_u = sum over sets T with u not in T that dominate V(H) - {u}.
 *
 * Input: graph6 lines (connected graphs H) on stdin.
 * Output: for each (H,u) whose D(G,x) passes Newton's inequalities (a
 * necessary condition for all roots to be real), one line
 *   <graph6 of H> <u> <coefficients of D(G,x) from degree 0 upward>
 * With -a, every (H,u) is printed.
 * With -d, a polynomial that passes Newton's inequalities is printed with
 * every (H,u) only when it has the form x^a (x+2)^b (x^2+3x+1)^c of the
 * sunlike graphs; any other polynomial is printed once, with the first
 * (H,u) that has it.
 * With -g, the program treats each input graph H itself instead of H with
 * a leaf, prints u as -1, and otherwise behaves as with -d.
 * A summary goes to stderr.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 16

static int parse_graph6(const char *s, int *n, uint32_t adj[MAXN]) {
    const unsigned char *p = (const unsigned char *)s;
    if (*p < 63 || *p > 126 - 1) return -1;
    int m = *p++ - 63;
    if (m > MAXN) return -1;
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
            int b = (val >> (5 - bit)) & 1;
            bit++;
            if (b) {
                adj[i] |= 1u << j;
                adj[j] |= 1u << i;
            }
        }
    }
    return 0;
}

/* Newton's inequalities on q(x) = D(x)/x^g of degree e:
 * a_k^2 * k * (e-k) >= a_{k-1} a_{k+1} (k+1) (e-k+1) for 1 <= k <= e-1. */
static int newton_ok(const int64_t *c, int deg) {
    int g = 0;
    while (g <= deg && c[g] == 0) g++;
    const int64_t *a = c + g;
    int e = deg - g;
    for (int k = 1; k <= e - 1; k++) {
        __int128 lhs = (__int128)a[k] * a[k] * k * (e - k);
        __int128 rhs = (__int128)a[k - 1] * a[k + 1] * (k + 1) * (e - k + 1);
        if (lhs < rhs) return 0;
    }
    return 1;
}

/* Whether c (degree deg) equals x^a (x+2)^b (x^2+3x+1)^c. */
static int sunlike_form(const int64_t *c, int deg) {
    int64_t q[MAXN + 2];
    int g = 0;
    while (g <= deg && c[g] == 0) g++;
    int e = deg - g;
    if (e < 0) return 0;
    for (int k = 0; k <= e; k++) q[k] = c[g + k];
    for (;;) {
        if (e == 0) return q[0] == 1;
        /* divide by x+2 when -2 is a root */
        int64_t r[MAXN + 2], carry = 0;
        for (int k = e; k >= 1; k--) { r[k - 1] = q[k] + carry; carry = -2 * r[k - 1]; }
        if (q[0] + carry == 0) {
            e--;
            for (int k = 0; k <= e; k++) q[k] = r[k];
            continue;
        }
        /* divide by x^2+3x+1 when the remainder vanishes */
        if (e < 2) return 0;
        int64_t w[MAXN + 2];
        for (int k = 0; k <= e; k++) w[k] = q[k];
        for (int k = e; k >= 2; k--) {
            int64_t t = w[k];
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

/* Set of coefficient vectors, open addressing over indices into a store. */
static int32_t *store;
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
    nslots = old ? old * 2 : (1u << 20);
    slots = calloc(nslots, sizeof *slots);
    store = realloc(store, (nslots / 2 + 1) * width * sizeof *store);
    if (!slots || !store) { fprintf(stderr, "out of memory\n"); exit(1); }
    for (size_t i = 0; i < old; i++) {
        if (!olds[i]) continue;
        int64_t c[MAXN + 2];
        for (size_t k = 0; k < width; k++) c[k] = store[(olds[i] - 1) * width + k];
        size_t j = hash_vec(c) & (nslots - 1);
        while (slots[j]) j = (j + 1) & (nslots - 1);
        slots[j] = olds[i];
    }
    free(olds);
}

/* Insert c; return 1 when it was not in the set. */
static int insert_new(const int64_t *c) {
    if (2 * (nstored + 1) > nslots) grow();
    size_t j = hash_vec(c) & (nslots - 1);
    while (slots[j]) {
        const int32_t *s = store + (slots[j] - 1) * width;
        size_t k = 0;
        while (k < width && s[k] == c[k]) k++;
        if (k == width) return 0;
        j = (j + 1) & (nslots - 1);
    }
    for (size_t k = 0; k < width; k++) store[nstored * width + k] = (int32_t)c[k];
    slots[j] = (uint32_t)++nstored;
    return 1;
}

int main(int argc, char **argv) {
    int print_all = argc > 1 && strcmp(argv[1], "-a") == 0;
    int whole = argc > 1 && strcmp(argv[1], "-g") == 0;
    int dedupe = whole || (argc > 1 && strcmp(argv[1], "-d") == 0);
    long long sunlike_pairs = 0;
    static char line[256];
    static uint32_t dom[1u << MAXN];
    static int64_t A[MAXN][MAXN + 2], B[MAXN][MAXN + 2];
    static uint64_t dombits[MAXN + 1][(1u << MAXN) / 64 + 1];
    static uint64_t contains[MAXN][(1u << MAXN) / 64 + 1];
    int contains_order = -1;
    uint32_t adj[MAXN];
    long long graphs = 0, pairs = 0, passed = 0;
    while (fgets(line, sizeof line, stdin)) {
        size_t len = strlen(line);
        while (len && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = 0;
        if (!len || line[0] == '>') continue;
        int m;
        if (parse_graph6(line, &m, adj)) { fprintf(stderr, "bad graph6: %s\n", line); return 1; }
        graphs++;
        uint32_t full = (m == 32) ? 0xffffffffu : ((1u << m) - 1);
        /* dombits[k]: the dominating sets of H of size k, as a bitset over T.
         * contains[u]: the sets T that contain u.  Then
         * A_u[k] = |dombits[k] & contains[u]| and
         * B_u[k] = |dombits[k]| - A_u[k] + (sets of size k leaving only u undominated). */
        size_t words = ((size_t)full >> 6) + 1;
        if (contains_order != m) {
            memset(contains, 0, sizeof contains);
            for (uint32_t T = 0; T <= full; T++)
                for (int u = 0; u < m; u++)
                    if (T >> u & 1) contains[u][T >> 6] |= 1ull << (T & 63);
            contains_order = m;
        }
        for (int k = 0; k <= m; k++) memset(dombits[k], 0, words * sizeof dombits[k][0]);
        int64_t only[MAXN][MAXN + 2];
        memset(only, 0, sizeof only);
        int64_t Dh[MAXN + 2] = {0};
        dom[0] = 0;
        for (uint32_t T = 1; T <= full; T++) {
            int v = __builtin_ctz(T);
            dom[T] = dom[T & (T - 1)] | adj[v] | (1u << v);
        }
        for (uint32_t T = 0; T <= full; T++) {
            uint32_t U = full & ~dom[T];
            int k = __builtin_popcount(T);
            if (U == 0) dombits[k][T >> 6] |= 1ull << (T & 63);
            else if ((U & (U - 1)) == 0) only[__builtin_ctz(U)][k]++;
        }
        for (int k = 0; k <= m; k++) {
            int64_t total = 0;
            for (size_t w = 0; w < words; w++) total += __builtin_popcountll(dombits[k][w]);
            Dh[k] = total;
            for (int u = 0; u < m; u++) {
                int64_t with_u = 0;
                for (size_t w = 0; w < words; w++)
                    with_u += __builtin_popcountll(dombits[k][w] & contains[u][w]);
                A[u][k] = with_u;
                B[u][k] = total - with_u + only[u][k];
            }
        }
        int n = whole ? m : m + 1;
        for (int u = whole ? -1 : 0; u < (whole ? 0 : m); u++) {
            int64_t c[MAXN + 2];
            for (int k = 0; k <= n; k++) {
                c[k] = whole ? Dh[k] : A[u][k] + (k ? A[u][k - 1] + B[u][k - 1] : 0);
            }
            pairs++;
            int ok = newton_ok(c, n);
            if (ok) passed++;
            int show = ok || print_all;
            if (ok && dedupe) {
                if (width == 0) width = (size_t)n + 1;
                if (width != (size_t)n + 1) { fprintf(stderr, "mixed orders\n"); return 1; }
                if (sunlike_form(c, n)) sunlike_pairs++;
                else show = insert_new(c);
            }
            if (show) {
                printf("%s %d", line, u);
                for (int k = 0; k <= n; k++) printf(" %lld", (long long)c[k]);
                printf("\n");
            }
        }
    }
    fprintf(stderr, "graphs %lld pairs %lld newton_passed %lld", graphs, pairs, passed);
    if (dedupe)
        fprintf(stderr, " sunlike_form_pairs %lld other_distinct %zu", sunlike_pairs, nstored);
    fprintf(stderr, "\n");
    return 0;
}
