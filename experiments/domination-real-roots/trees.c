/*
 * Domination polynomials of trees, checked against Oboudi's conjecture.
 *
 * Input: parent arrays from `gentreeg -p` (one tree per line, vertex 1 is
 * the root with parent 0, every other vertex i has parent p[i] < i).
 *
 * For a vertex v rooted at its subtree, with S a vertex set:
 *   a(v): v in S, and every vertex of the subtree is dominated;
 *   b(v): v not in S, v has a child in S, every vertex is dominated;
 *   c(v): v not in S, no child in S, every other vertex is dominated.
 * a(v) = x prod (a+b+c)(w),  c(v) = prod b(w),  b(v) = prod (a+b)(w) - c(v),
 * over the children w, and D(T,x) = a(root) + b(root).
 *
 * A polynomial with only real roots satisfies Newton's inequalities.  For
 * each tree whose polynomial passes them:
 *   - a polynomial x^a (x+2)^b (x^2+3x+1)^c has only real roots; the tree is
 *     printed with the tag NOT_SUNLIKE if it is not sunlike (a counterexample);
 *   - any other polynomial is printed once, tagged OTHER, with the first tree
 *     that has it, for an exact test of its roots.
 * A sunlike tree is K_2, or a tree in which every vertex of degree at least
 * two carries one or two leaves.
 * With -a, every tree is printed with the tag ALL and no filtering.
 * A summary goes to stderr.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 40
typedef int64_t poly[MAXN + 2];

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
    int64_t q[MAXN + 2], r[MAXN + 2], w[MAXN + 2];
    int g = 0;
    while (g <= deg && c[g] == 0) g++;
    int e = deg - g;
    if (e < 0) return 0;
    for (int k = 0; k <= e; k++) q[k] = c[g + k];
    for (;;) {
        if (e == 0) return q[0] == 1;
        int64_t carry = 0;
        for (int k = e; k >= 1; k--) { r[k - 1] = q[k] + carry; carry = -2 * r[k - 1]; }
        if (q[0] + carry == 0) {
            e--;
            for (int k = 0; k <= e; k++) q[k] = r[k];
            continue;
        }
        if (e < 2) return 0;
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
    nslots = old ? old * 2 : (1u << 20);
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

static int insert_new(const int64_t *c) {
    if (2 * (nstored + 1) > nslots) grow();
    size_t j = hash_vec(c) & (nslots - 1);
    while (slots[j]) {
        if (memcmp(store + (slots[j] - 1) * width, c, width * sizeof *c) == 0) return 0;
        j = (j + 1) & (nslots - 1);
    }
    memcpy(store + nstored * width, c, width * sizeof *c);
    slots[j] = (uint32_t)++nstored;
    return 1;
}

/* r = p * q, truncated to degree MAXN+1 (degrees never exceed n). */
static void mul(int64_t *r, const int64_t *p, int dp, const int64_t *q, int dq) {
    int64_t t[MAXN + 2] = {0};
    for (int i = 0; i <= dp; i++) {
        if (!p[i]) continue;
        for (int j = 0; j <= dq; j++) t[i + j] += p[i] * q[j];
    }
    memcpy(r, t, sizeof t);
}

static int is_sunlike(int n, const int *deg, const int *parent) {
    if (n == 2) return 1;
    int leaves_at[MAXN + 1] = {0};
    for (int v = 1; v <= n; v++) {
        if (deg[v] != 1) continue;
        int w = (v == 1) ? -1 : parent[v];
        if (v == 1) {
            for (int u = 2; u <= n; u++) if (parent[u] == 1) w = u;
        }
        leaves_at[w]++;
    }
    for (int v = 1; v <= n; v++) {
        if (deg[v] >= 2 && (leaves_at[v] < 1 || leaves_at[v] > 2)) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    int print_all = argc > 1 && strcmp(argv[1], "-a") == 0;
    static char line[1024];
    static poly a[MAXN + 1], b[MAXN + 1], c[MAXN + 1], all[MAXN + 1], ab[MAXN + 1], bb[MAXN + 1];
    int parent[MAXN + 1], deg[MAXN + 1], size[MAXN + 1];
    long long trees = 0, passed = 0, sunlike_form_trees = 0, not_sunlike = 0;
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '>' || line[0] == '\n') continue;
        int n = 0;
        char *p = line, *end;
        for (;;) {
            long v = strtol(p, &end, 10);
            if (end == p) break;
            if (n >= MAXN) { fprintf(stderr, "tree too large\n"); return 1; }
            parent[++n] = (int)v;
            p = end;
        }
        if (n < 2) continue;
        trees++;
        for (int v = 1; v <= n; v++) deg[v] = 0;
        for (int v = 2; v <= n; v++) {
            if (parent[v] < 1 || parent[v] >= v) { fprintf(stderr, "unexpected parent order\n"); return 1; }
            deg[v]++;
            deg[parent[v]]++;
        }
        for (int v = 1; v <= n; v++) {
            memset(all[v], 0, sizeof(poly));
            memset(ab[v], 0, sizeof(poly));
            memset(bb[v], 0, sizeof(poly));
            all[v][0] = ab[v][0] = bb[v][0] = 1;
            size[v] = 1;
        }
        for (int v = n; v >= 1; v--) {
            /* children of v are already folded into all, ab, bb */
            int d = size[v] - 1;
            memset(a[v], 0, sizeof(poly));
            for (int k = 0; k <= d; k++) a[v][k + 1] = all[v][k];
            memcpy(c[v], bb[v], sizeof(poly));
            for (int k = 0; k <= MAXN + 1; k++) b[v][k] = ab[v][k] - bb[v][k];
            if (v == 1) break;
            int w = parent[v];
            int64_t s3[MAXN + 2], s2[MAXN + 2];
            for (int k = 0; k <= MAXN + 1; k++) {
                s3[k] = a[v][k] + b[v][k] + c[v][k];
                s2[k] = a[v][k] + b[v][k];
            }
            int dw = size[w] - 1, dv = size[v];
            mul(all[w], all[w], dw, s3, dv);
            mul(ab[w], ab[w], dw, s2, dv);
            mul(bb[w], bb[w], dw, b[v], dv);
            size[w] += size[v];
        }
        int64_t dpoly[MAXN + 2];
        for (int k = 0; k <= n; k++) dpoly[k] = a[1][k] + b[1][k];
        if (print_all) {
            printf("ALL");
            for (int k = 0; k <= n; k++) printf(" %lld", (long long)dpoly[k]);
            printf(" |");
            for (int v = 1; v <= n; v++) printf(" %d", parent[v]);
            printf(" | %d\n", is_sunlike(n, deg, parent));
            continue;
        }
        if (!newton_ok(dpoly, n)) continue;
        passed++;
        int show = 0;
        const char *tag = "";
        if (sunlike_form(dpoly, n)) {
            sunlike_form_trees++;
            if (!is_sunlike(n, deg, parent)) { not_sunlike++; show = 1; tag = "NOT_SUNLIKE"; }
        } else {
            if (width == 0) width = (size_t)n + 1;
            if (width != (size_t)n + 1) { fprintf(stderr, "mixed orders\n"); return 1; }
            if (insert_new(dpoly)) { show = 1; tag = "OTHER"; }
        }
        if (show) {
            printf("%s", tag);
            for (int k = 0; k <= n; k++) printf(" %lld", (long long)dpoly[k]);
            printf(" |");
            for (int v = 1; v <= n; v++) printf(" %d", parent[v]);
            printf("\n");
        }
    }
    fprintf(stderr, "trees %lld newton_passed %lld sunlike_form %lld not_sunlike %lld other_distinct %zu\n",
            trees, passed, sunlike_form_trees, not_sunlike, nstored);
    return 0;
}
