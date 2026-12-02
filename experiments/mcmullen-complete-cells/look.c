// look CNF NSPLIT
//
// Lookahead for cube and conquer. Reads cubes from standard input, one per line (literals,
// ended by 0), and answers each with one line:
//   U                 unit propagation refutes the cube
//   S v l1 l2 ... 0   split on variable v (one of the first NSPLIT variables); l1, l2, ... are
//                     literals that follow from the cube: for each, unit propagation refutes
//                     the cube with the literals before it and its negation
//   N l1 l2 ... 0     no candidate is left unassigned
// The split variable maximises (literals implied by v + 1) * (literals implied by -v + 1).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int nv;
static signed char *val;            // by literal index
static int *trail, nt, qhead;
static int **bins, *nbin, *cbin;    // implications of a true literal, from binary clauses
static int *pool; static long npool, cpool;
static long *cstart; static int *clen; static long ncl, ccl;
static long **watch; static int *nwatch, *cwatch;

static int idx(int lit) { return lit > 0 ? 2 * lit : -2 * lit + 1; }

static void add_bin(int a, int b) { // a true implies b true
  int i = idx(a);
  if (nbin[i] == cbin[i]) { cbin[i] = cbin[i] ? 2 * cbin[i] : 4; bins[i] = realloc(bins[i], cbin[i] * sizeof(int)); }
  bins[i][nbin[i]++] = b;
}
static void add_watch(int lit, long c) {
  int i = idx(lit);
  if (nwatch[i] == cwatch[i]) { cwatch[i] = cwatch[i] ? 2 * cwatch[i] : 4; watch[i] = realloc(watch[i], cwatch[i] * sizeof(long)); }
  watch[i][nwatch[i]++] = c;
}

static int assign(int lit) { // 0 on conflict
  int i = idx(lit);
  if (val[i] > 0) return 1;
  if (val[i] < 0) return 0;
  val[i] = 1; val[i ^ 1] = -1; trail[nt++] = lit;
  return 1;
}

static int propagate(void) { // 0 on conflict
  while (qhead < nt) {
    int lit = trail[qhead++], i = idx(lit);
    for (int k = 0; k < nbin[i]; k++) if (!assign(bins[i][k])) return 0;
    int f = i ^ 1, keep = 0; // clauses that watch the literal that became false
    long *w = watch[f];
    for (int k = 0; k < nwatch[f]; k++) {
      long c = w[k]; int *p = pool + cstart[c], n = clen[c];
      if (p[0] == -lit) { p[0] = p[1]; p[1] = -lit; }
      if (val[idx(p[0])] > 0) { w[keep++] = c; continue; }
      int moved = 0;
      for (int j = 2; j < n; j++) if (val[idx(p[j])] >= 0) { int t = p[1]; p[1] = p[j]; p[j] = t; add_watch(p[1], c); moved = 1; break; }
      if (moved) continue;
      w[keep++] = c;
      if (!assign(p[0])) { for (k++; k < nwatch[f]; k++) w[keep++] = w[k]; nwatch[f] = keep; return 0; }
    }
    nwatch[f] = keep;
  }
  return 1;
}

static void undo(int mark) {
  while (nt > mark) { int i = idx(trail[--nt]); val[i] = 0; val[i ^ 1] = 0; }
  qhead = nt;
}

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  FILE *f = fopen(argv[1], "r");
  int nsplit = atoi(argv[2]);
  long nc;
  char line[256];
  if (!f) return 2;
  do { if (!fgets(line, sizeof line, f)) return 2; } while (line[0] != 'p');
  if (sscanf(line, "p cnf %d %ld", &nv, &nc) != 2) return 2;
  int nl = 2 * nv + 2;
  val = calloc(nl, 1); trail = malloc((nv + 1) * sizeof(int));
  bins = calloc(nl, sizeof(int *)); nbin = calloc(nl, sizeof(int)); cbin = calloc(nl, sizeof(int));
  watch = calloc(nl, sizeof(long *)); nwatch = calloc(nl, sizeof(int)); cwatch = calloc(nl, sizeof(int));
  int *buf = malloc((nv + 1) * sizeof(int)), n = 0, x, nunit = 0, *units = malloc((nv + 1) * sizeof(int));
  while (fscanf(f, "%d", &x) == 1) {
    if (x) { buf[n++] = x; continue; }
    if (n == 1) units[nunit++] = buf[0];
    else if (n == 2) { add_bin(-buf[0], buf[1]); add_bin(-buf[1], buf[0]); }
    else {
      while (npool + n > cpool) { cpool = cpool ? 2 * cpool : 1 << 22; pool = realloc(pool, cpool * sizeof(int)); }
      if (ncl == ccl) { ccl = ccl ? 2 * ccl : 1 << 16; cstart = realloc(cstart, ccl * sizeof(long)); clen = realloc(clen, ccl * sizeof(int)); }
      memcpy(pool + npool, buf, n * sizeof(int)); cstart[ncl] = npool; clen[ncl] = n; npool += n;
      add_watch(buf[0], ncl); add_watch(buf[1], ncl); ncl++;
    }
    n = 0;
  }
  fclose(f);
  int rootok = 1;
  for (int k = 0; k < nunit; k++) if (!assign(units[k])) rootok = 0;
  if (rootok && !propagate()) rootok = 0;
  int root = nt;
  int *forced = malloc((nv + 1) * sizeof(int));
  for (;;) {
    int ok = rootok, nf = 0;
    n = 0;
    while (scanf("%d", &x) == 1 && x) buf[n++] = x;
    if (feof(stdin) && n == 0) break;
    undo(root);
    for (int k = 0; k < n && ok; k++) ok = assign(buf[k]);
    if (ok) ok = propagate();
    int best = 0; double bestscore = -1;
    for (int v = 1; v <= nsplit && ok; v++) {
      if (val[idx(v)]) continue;
      int mark = nt;
      int a = assign(v) && propagate(); long ca = nt - mark; undo(mark);
      int b = assign(-v) && propagate(); long cb = nt - mark; undo(mark);
      if (!a && !b) { ok = 0; break; }
      if (!a || !b) { int l = a ? v : -v; forced[nf++] = l; assign(l); ok = propagate(); continue; }
      double s = (double)(ca + 1) * (double)(cb + 1);
      if (s > bestscore) { bestscore = s; best = v; }
    }
    if (!ok) printf("U\n");
    else {
      if (best && val[idx(best)]) { // fixed by a later forced literal: take any unassigned candidate
        best = 0;
        for (int v = 1; v <= nsplit; v++) if (!val[idx(v)]) { best = v; break; }
      }
      if (best) printf("S %d", best); else printf("N");
      for (int k = 0; k < nf; k++) printf(" %d", forced[k]);
      printf(" 0\n");
    }
    fflush(stdout);
  }
  return 0;
}
