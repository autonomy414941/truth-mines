// treecheck CNF K < tree.txt
// Checks that the leaves of a splitting tree cover every assignment that satisfies the CNF.
// The CNF's first N = vars/K clauses must be "number n has some colour": (n-1)*K+1 ... (n-1)*K+K.
// tree.txt: one line per split node:  n  d  c_1 ... c_d  m  k_1 ... k_m
//   the node's cube is the d positive literals c_i; the node fixes number n; its kept children are
//   cube + "n has colour k_j". For every other colour k the program checks by its own unit propagation
//   that the CNF, the cube and "n has colour k" are contradictory.
// Then every kept child must be either a split node of the file or a leaf listed in leaves.txt
// (argv[3]: one cube per line, literals then 0). The root (empty cube) must be a split node or a leaf.
// Prints the counts and "TREE COVERS" on success; exits 1 at the first failure.
// Two cubes are the same when they have the same literals in the same order.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int nv, nc, K; static int *cl, *cstart, *clen; static signed char *val; static int *trail, nt;
#define LIT(l) ((l) > 0 ? 2 * (l) : 2 * (-(l)) + 1)
static inline int value(int l) { int v = val[abs(l)]; return l > 0 ? v : -v; }
static int *occ_start, *occ; // occurrences of the negation of each literal: clauses to visit when the literal becomes true
static int assign(int l) { if (value(l) == 1) return 1; if (value(l) == -1) return 0; val[abs(l)] = l > 0 ? 1 : -1; trail[nt++] = l; return 1; }
// Unit propagation without watches: visit every clause that contains a literal that just became false.
static int propagate(int from) {
  for (int i = from; i < nt; i++) { int l = trail[i], f = LIT(-l);
    for (int e = occ_start[f]; e < occ_start[f + 1]; e++) { int c = occ[e], un = 0, sat = 0, last = 0;
      for (int j = cstart[c]; j < cstart[c] + clen[c]; j++) { int v = value(cl[j]); if (v == 1) { sat = 1; break; } if (v == 0) { un++; last = cl[j]; } }
      if (sat) continue;
      if (un == 0) return 0;
      if (un == 1 && !assign(last)) return 0; } }
  return 1; }
static void undo(int to) { while (nt > to) val[abs(trail[--nt])] = 0; }
typedef struct { long at; int d; } cube; // d literals at pool[at]
static int *pool; static long pcap, pn;
static cube keep_cube(int *c, int d) { cube x = {pn, d}; if (d == 0) return x;
  while (pn + d > pcap) { pcap = pcap ? 2 * pcap : 1 << 20; pool = realloc(pool, pcap * sizeof(int)); }
  memcpy(pool + pn, c, d * sizeof(int)); pn += d; return x; }
static int cmpc(const void *a, const void *b) { const cube *x = a, *y = b; if (x->d != y->d) return x->d < y->d ? -1 : 1;
  if (x->d == 0) return 0;
  return memcmp(pool + x->at, pool + y->at, x->d * sizeof(int)); }
static int has(cube *a, long n, cube x) { return bsearch(&x, a, n, sizeof x, cmpc) != NULL; }
int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: treecheck CNF K leaves.txt < tree.txt\n"); return 2; }
  FILE *f = fopen(argv[1], "r"); K = atoi(argv[2]); if (!f || fscanf(f, "p cnf %d %d", &nv, &nc) != 2) return 2;
  long cap = 1 << 24, nl = 0; cl = malloc(cap * sizeof(int)); cstart = malloc((nc + 1) * sizeof(int)); clen = malloc(nc * sizeof(int));
  for (int c = 0; c < nc; c++) { cstart[c] = nl; int l; while (fscanf(f, "%d", &l) == 1 && l) { if (nl == cap) { cap *= 2; cl = realloc(cl, cap * sizeof(int)); } cl[nl++] = l; } clen[c] = nl - cstart[c]; }
  fclose(f); int N = nv / K;
  for (int n = 1; n <= N; n++) { int c = n - 1; if (clen[c] != K) { printf("FAIL: clause %d is not the colour clause of %d\n", c + 1, n); return 1; }
    for (int k = 0; k < K; k++) if (cl[cstart[c] + k] != (n - 1) * K + k + 1) { printf("FAIL: clause %d is not the colour clause of %d\n", c + 1, n); return 1; } }
  occ_start = calloc(2 * nv + 4, sizeof(int)); for (long i = 0; i < nl; i++) occ_start[LIT(cl[i]) + 1]++;
  for (int i = 1; i <= 2 * nv + 2; i++) occ_start[i] += occ_start[i - 1];
  occ = malloc(nl * sizeof(int)); int *fill = calloc(2 * nv + 3, sizeof(int));
  for (int c = 0; c < nc; c++) for (int j = cstart[c]; j < cstart[c] + clen[c]; j++) { int x = LIT(cl[j]); occ[occ_start[x] + fill[x]++] = c; }
  val = calloc(nv + 1, 1); trail = malloc((nv + 1) * sizeof(int)); nt = 0;
  // unit clauses of the CNF itself
  for (int c = 0; c < nc; c++) if (clen[c] == 1 && !assign(cl[cstart[c]])) { printf("CNF refuted by its units\n"); return 1; }
  if (!propagate(0)) { printf("CNF refuted by unit propagation: TREE COVERS\n"); return 0; }
  int base = nt;
  // leaves
  FILE *lf = fopen(argv[3], "r"); if (!lf) return 2; long lcap = 1 << 16, nleaf = 0; cube *leaf = malloc(lcap * sizeof(cube)); int buf[4096], d = 0, l;
  while (fscanf(lf, "%d", &l) == 1) { if (l) { if (d >= 4000) return 2; buf[d++] = l; continue; } if (nleaf == lcap) { lcap *= 2; leaf = realloc(leaf, lcap * sizeof(cube)); } leaf[nleaf++] = keep_cube(buf, d); d = 0; }
  fclose(lf); qsort(leaf, nleaf, sizeof(cube), cmpc);
  // split nodes: first pass stores them, second pass checks children
  long scap = 1 << 16, ns = 0, kcap = 1 << 20, nk = 0; cube *node = malloc(scap * sizeof(cube)), *kid = malloc(kcap * sizeof(cube));
  long pruned = 0, rootseen = 0; int n, m;
  while (scanf("%d %d", &n, &d) == 2) {
    if (d < 0 || d > 4000) return 2;
    for (int i = 0; i < d; i++) if (scanf("%d", &buf[i]) != 1) return 2;
    if (scanf("%d", &m) != 1) return 2;
    int keep[64] = {0};
    for (int j = 0; j < m; j++) { int k; if (scanf("%d", &k) != 1 || k < 0 || k >= K) return 2; keep[k] = 1; }
    if (n < 1 || n > N) { printf("FAIL: bad number %d\n", n); return 1; }
    if (ns == scap) { scap *= 2; node = realloc(node, scap * sizeof(cube)); } node[ns++] = keep_cube(buf, d); if (d == 0) rootseen = 1;
    int okc = 1; for (int i = 0; i < d && okc; i++) { if (buf[i] < 1 || buf[i] > nv) return 2; okc = assign(buf[i]); }
    if (okc) okc = propagate(base);
    if (okc) { int mark = nt;
      for (int k = 0; k < K; k++) { int v = (n - 1) * K + k + 1;
        if (keep[k]) { buf[d] = v; if (nk == kcap) { kcap *= 2; kid = realloc(kid, kcap * sizeof(cube)); } kid[nk++] = keep_cube(buf, d + 1); continue; }
        int ok = assign(v) && propagate(mark); undo(mark);
        if (ok) { printf("FAIL: colour %d of number %d is not refuted under a cube of depth %d\n", k, n, d); return 1; } pruned++; } }
    // a cube that unit propagation refutes covers nothing, so its children need no check
    undo(base); }
  qsort(node, ns, sizeof(cube), cmpc);
  long leafkids = 0; for (long i = 0; i < nk; i++) { if (has(node, ns, kid[i])) continue; if (has(leaf, nleaf, kid[i])) { leafkids++; continue; } printf("FAIL: a kept child is neither split nor a leaf\n"); return 1; }
  if (!rootseen) { cube root = {0, 0}; if (!has(leaf, nleaf, root)) { printf("FAIL: the root is missing\n"); return 1; } }
  printf("split nodes %ld, kept children %ld (%ld of them leaves), colours refuted by unit propagation %ld, leaves listed %ld\nTREE COVERS\n", ns, nk, leafkids, pruned, nleaf);
  return 0; }
