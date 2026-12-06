/* Brute-force count of labelled facet paths, sharing no code with enumerate_paths.py.
 *
 * Counts the sequences F_0, ..., F_k of d-subsets of {0, ..., n-1} with F_0 = {0, ..., d-1},
 * F_{i+1} obtained from F_i by one pivot (remove one element, add one element), no two
 * d-sets at index distance >= 2 sharing d-1 or more elements, and F_k disjoint from F_0.
 * With a fourth argument "fixed", only paths whose first pivot removes 0 and adds d are counted
 * and the count is multiplied by d * (n - d): the permutations of {0, ..., d-1} and of
 * {d, ..., n-1} preserve the set of paths and act transitively on first pivots.
 *
 * Usage: count_labelled_paths d n k [fixed]
 */
#include <stdio.h>
#include <stdlib.h>

static int d, n, k;
static unsigned facets[64];
static unsigned long long count;

static void dfs(int step) {
    unsigned cur = facets[step];
    unsigned first = facets[0];
    if (step == k) {
        if ((cur & first) == 0) count++;
        return;
    }
    if (__builtin_popcount(cur & first) > k - step) return;
    for (int v = 0; v < n; v++) {
        if (!(cur >> v & 1u)) continue;
        for (int e = 0; e < n; e++) {
            if (cur >> e & 1u) continue;
            unsigned f = (cur & ~(1u << v)) | (1u << e);
            int ok = 1;
            for (int i = 0; i < step; i++) {
                if (__builtin_popcount(f & facets[i]) >= d - 1) { ok = 0; break; }
            }
            if (!ok) continue;
            facets[step + 1] = f;
            dfs(step + 1);
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) { fprintf(stderr, "usage: %s d n k [fixed]\n", argv[0]); return 2; }
    d = atoi(argv[1]); n = atoi(argv[2]); k = atoi(argv[3]);
    if (n > 31 || k > 62 || d < 2) { fprintf(stderr, "out of range\n"); return 2; }
    facets[0] = (1u << d) - 1u;
    if (argc == 5) {
        facets[1] = (facets[0] & ~1u) | (1u << d);
        dfs(1);
        count *= (unsigned long long)d * (unsigned long long)(n - d);
    } else {
        dfs(0);
    }
    printf("d=%d n=%d k=%d labelled=%llu%s\n", d, n, k, count, argc == 5 ? " (first pivot fixed)" : "");
    return 0;
}
