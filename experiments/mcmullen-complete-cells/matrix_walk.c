// matrix_walk MATRIX SECONDS SEED [SWEEP] [WEIGHT] [TSTART] [TEND] [REPEAT] [STATE] [CENTER]
//
// Random walk on arrangements of N hyperplanes through the origin of R^R (N hyperplanes of
// projective (R-1)-space), looking for one with no complete cell. Unlike om_walk, every state is
// a real matrix, so a state with no complete cell is an arrangement, not only an oriented matroid.
// MATRIX is a text file: "N R", then N rows of R numbers (the normals).
//
// A move takes one row v and a random direction w and slides v along v + t w. The cells change
// only when R hyperplanes pass through a common point; the first such t > 0 collapses a simplex
// cell and reopens it on the other side (a mutation). The move goes to the middle between the
// first and the second such t, so it performs exactly one mutation. The cells are kept as in
// om_walk (sign vectors, number of bounding hyperplanes), and the mutation is applied there.
// The walk is a simulated annealing on  #(cells bounded by all N) + WEIGHT * #(bounded by N-1).
// After every sweep the program recomputes all cells from the matrix and compares; on a
// difference it reports the count and takes the recomputed cells.
// It prints the matrix with the fewest complete cells it saw ("FOUND" when that number is 0).
// With STATE it writes after every sweep the current matrix to STATE.cur and the matrix with the
// fewest complete cells to STATE.best; either file can be the MATRIX of a later run.
// With CENTER > 0, each time the walk takes up a row it first moves that row away from the
// nearest walls, CENTER times: the row goes along the normal of the nearest wall by half the
// difference between its distances to the nearest and the second nearest wall. No wall is
// crossed, so the cells stay the same, and the minors stay away from zero.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 20
#define MAXR 10
static int N, R, NS, ALL;
static double V[MAXN][MAXR], bestV[MAXN][MAXR];
static unsigned char *tope, *deg, *scratch;
static signed char *chi;
static long hist[MAXN + 1];
static int *simp, nsimp, *where;
static int nsub, *submask, *lst[MAXN], nlst;
static double *cof;
static long *stamp, ver[MAXN];
static uint64_t rng_state;

static uint64_t rnd(void) {
  rng_state ^= rng_state >> 12; rng_state ^= rng_state << 25; rng_state ^= rng_state >> 27;
  return rng_state * 2685821657736338717ULL;
}
static double unif(void) { return ((rnd() >> 11) + 0.5) * (1.0 / 9007199254740992.0); }
static double gauss(void) { return sqrt(-2 * log(unif())) * cos(6.283185307179586 * unif()); }

static void list_add(int x) { where[x] = nsimp; simp[nsimp++] = x; }
static void list_del(int x) { int p = where[x], y = simp[--nsimp]; simp[p] = y; where[y] = p; where[x] = -1; }
static void enter(int x) { hist[deg[x]]++; if (deg[x] == R) list_add(x); }
static void leave(int x) { hist[deg[x]]--; if (deg[x] == R) list_del(x); }

static void toggle(int x, int v) {
  if (v < 0) { leave(x); tope[x] = 0; }
  for (int e = 0; e < N; e++) {
    int y = x ^ (1 << e);
    if (tope[y]) { leave(y); deg[y] += v; enter(y); } else deg[y] += v;
  }
  if (v > 0) { tope[x] = 1; enter(x); }
}

static int facet_mask(int x) {
  int b = 0;
  for (int e = 0; e < N; e++) if (tope[x ^ (1 << e)]) b |= 1 << e;
  return b;
}

static int mutate(int x) {
  int b = facet_mask(x), y = x ^ b;
  toggle(x, -1); toggle(ALL ^ x, -1);
  toggle(y, 1); toggle(ALL ^ y, 1);
  return y;
}

static double det(double m[MAXR][MAXR], int n) {
  double d = 1;
  for (int c = 0; c < n; c++) {
    int p = c;
    for (int i = c + 1; i < n; i++) if (fabs(m[i][c]) > fabs(m[p][c])) p = i;
    if (m[p][c] == 0) return 0;
    if (p != c) { for (int j = 0; j < n; j++) { double t = m[p][j]; m[p][j] = m[c][j]; m[c][j] = t; } d = -d; }
    d *= m[c][c];
    for (int i = c + 1; i < n; i++) { double f = m[i][c] / m[c][c]; for (int j = c; j < n; j++) m[i][j] -= f * m[c][j]; }
  }
  return d;
}

// the cells of the matrix V, computed from the signs of its maximal minors; returns the smallest |minor|
static double cells_of_matrix(unsigned char *out) {
  double smallest = INFINITY;
  for (int b = 0; b < NS; b++) {
    if (__builtin_popcount(b) != R) continue;
    double m[MAXR][MAXR]; int i = 0;
    for (int e = 0; e < N; e++) if (b >> e & 1) { for (int j = 0; j < R; j++) m[i][j] = V[e][j]; i++; }
    double d = det(m, R);
    chi[b] = d > 0 ? 1 : -1;
    if (fabs(d) < smallest) smallest = fabs(d);
  }
  memset(out, 1, (size_t)1 << N);
  for (int s = 0; s < NS; s++) {
    if (__builtin_popcount(s) != R + 1) continue;
    int pat = 0, i = 0;
    for (int e = 0; e < N; e++) if (s >> e & 1) {
      int sign = chi[s ^ (1 << e)]; if (i & 1) sign = -sign;
      if (sign > 0) pat |= 1 << e;
      i++;
    }
    int rest = ALL ^ s;
    for (int q = rest;; q = (q - 1) & rest) {
      out[pat | q] = 0; out[(s ^ pat) | q] = 0;
      if (q == 0) break;
    }
  }
  return smallest;
}

static void rebuild(const unsigned char *t) {
  memset(tope, 0, NS); memset(deg, 0, NS); memset(hist, 0, sizeof hist); nsimp = 0;
  for (int x = 0; x < NS; x++) where[x] = -1;
  for (int x = 0; x < NS; x++) if (t[x]) toggle(x, 1);
}

// a vector orthogonal to the R-1 rows of the subset d
static void normal_of(int d, double *out) {
  double m[MAXR][MAXR]; int rows = 0, piv[MAXR], used[MAXR] = {0};
  for (int e = 0; e < N; e++) if (d >> e & 1) { for (int j = 0; j < R; j++) m[rows][j] = V[e][j]; rows++; }
  for (int r = 0; r < R - 1; r++) {
    int pr = r, pc = -1; double big = -1;
    for (int i = r; i < R - 1; i++) for (int j = 0; j < R; j++) if (!used[j] && fabs(m[i][j]) > big) { big = fabs(m[i][j]); pr = i; pc = j; }
    if (pr != r) for (int j = 0; j < R; j++) { double t = m[pr][j]; m[pr][j] = m[r][j]; m[r][j] = t; }
    piv[r] = pc; used[pc] = 1;
    for (int i = 0; i < R - 1; i++) if (i != r) { double f = m[i][pc] / m[r][pc]; for (int j = 0; j < R; j++) m[i][j] -= f * m[r][j]; }
  }
  int free_col = 0;
  while (used[free_col]) free_col++;
  double norm = 1;
  out[free_col] = 1;
  for (int r = 0; r < R - 1; r++) { out[piv[r]] = -m[r][free_col] / m[r][piv[r]]; norm += out[piv[r]] * out[piv[r]]; }
  norm = 1 / sqrt(norm);
  for (int j = 0; j < R; j++) out[j] *= norm;
}

static void refresh(int i) {
  for (int k = 0; k < nlst; k++) {
    int s = lst[i][k]; long v = 0;
    for (int e = 0; e < N; e++) if (submask[s] >> e & 1) v += ver[e];
    if (stamp[s] != v) { normal_of(submask[s], cof + (long)s * R); stamp[s] = v; }
  }
}

// b[k] = (normal k) . w, and tt[k] = the positive t with (normal k) . (row + t w) = 0, or infinity
static void crossing_times(int n, double *qc[MAXR], const double *w, const double *restrict a, double *restrict b, double *restrict tt) {
  for (int k = 0; k < n; k++) b[k] = 0;
  for (int j = 0; j < R; j++) {
    const double *restrict q = qc[j]; double wj = w[j];
    for (int k = 0; k < n; k++) b[k] += q[k] * wj;
  }
  for (int k = 0; k < n; k++) { double t = -a[k] / b[k]; tt[k] = t > 0 ? t : INFINITY; }
}

static double dot(const double *a, const double *b) { double s = 0; for (int j = 0; j < R; j++) s += a[j] * b[j]; return s; }

// the simplex that collapses when row i reaches v, a combination of the rows of d; p is orthogonal to them
static int simplex_before(int i, int d, const double *v, const double *w, const double *p) {
  double m[MAXR][MAXR + 1], wp = dot(w, p);
  int col[MAXR], row[MAXR], nc = 0, used[MAXR] = {0}, x = 0;
  for (int e = 0; e < N; e++) if (d >> e & 1) col[nc++] = e;
  for (int r = 0; r < R; r++) { for (int c = 0; c < nc; c++) m[r][c] = V[col[c]][r]; m[r][nc] = -v[r]; }
  for (int c = 0; c < nc; c++) {
    int pr = -1; double big = -1;
    for (int r = 0; r < R; r++) if (!used[r] && fabs(m[r][c]) > big) { big = fabs(m[r][c]); pr = r; }
    used[pr] = 1; row[c] = pr;
    for (int r = 0; r < R; r++) if (r != pr) { double f = m[r][c] / m[pr][c]; for (int j = c; j <= nc; j++) m[r][j] -= f * m[pr][j]; }
  }
  // v = - sum of alpha[c] * row col[c]
  for (int c = 0; c < nc; c++) if (m[row[c]][nc] / m[row[c]][c] * wp < 0) x |= 1 << col[c];
  if (wp < 0) x |= 1 << i;
  for (int e = 0; e < N; e++) if (e != i && !(d >> e & 1) && dot(V[e], p) > 0) x |= 1 << e;
  return x;
}

static void write_matrix(FILE *f, double m[MAXN][MAXR]) {
  fprintf(f, "%d %d\n", N, R);
  for (int i = 0; i < N; i++) { for (int j = 0; j < R; j++) fprintf(f, "%.17g ", m[i][j]); fprintf(f, "\n"); }
}
static void print_matrix(double m[MAXN][MAXR]) { write_matrix(stdout, m); }
static void save_matrix(const char *state, const char *suffix, double m[MAXN][MAXR]) {
  char name[1024], tmp[1040];
  snprintf(name, sizeof name, "%s.%s", state, suffix);
  snprintf(tmp, sizeof tmp, "%s.tmp", name);
  FILE *f = fopen(tmp, "w");
  if (!f) return;
  write_matrix(f, m);
  fclose(f);
  rename(tmp, name);
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: matrix_walk MATRIX SECONDS SEED [SWEEP] [WEIGHT] [TSTART] [TEND] [REPEAT] [STATE] [CENTER]\n"); return 2; }
  FILE *f = fopen(argv[1], "r");
  if (!f || fscanf(f, "%d %d", &N, &R) != 2 || N > MAXN || R >= N || R > MAXR) return 2;
  for (int i = 0; i < N; i++) for (int j = 0; j < R; j++) if (fscanf(f, "%lf", &V[i][j]) != 1) return 2;
  fclose(f);
  for (int i = 0; i < N; i++) { double s = 1 / sqrt(dot(V[i], V[i])); for (int j = 0; j < R; j++) V[i][j] *= s; }
  double seconds = atof(argv[2]);
  rng_state = 88172645463325252ULL ^ (strtoull(argv[3], NULL, 10) * 0x9E3779B97F4A7C15ULL);
  for (int i = 0; i < 20; i++) rnd();
  long sweep = argc > 4 ? atol(argv[4]) : 1000000;
  double weight = argc > 5 ? atof(argv[5]) : 0.1, tstart = argc > 6 ? atof(argv[6]) : 1.0, tend = argc > 7 ? atof(argv[7]) : 0.05;
  int repeat = argc > 8 ? atoi(argv[8]) : 200;
  const char *state = argc > 9 && argv[9][0] != '-' ? argv[9] : NULL;
  int center = argc > 10 ? atoi(argv[10]) : 0;
  NS = 1 << N; ALL = NS - 1;
  tope = calloc(NS, 1); deg = calloc(NS, 1); scratch = calloc(NS, 1); chi = calloc(NS, 1);
  simp = malloc(NS * sizeof(int)); where = malloc(NS * sizeof(int));
  for (int b = 0; b < NS; b++) if (__builtin_popcount(b) == R - 1) nsub++;
  submask = malloc(nsub * sizeof(int)); cof = malloc((long)nsub * R * sizeof(double)); stamp = malloc(nsub * sizeof(long));
  nsub = 0;
  for (int b = 0; b < NS; b++) if (__builtin_popcount(b) == R - 1) { stamp[nsub] = -1; submask[nsub++] = b; }
  for (int i = 0; i < N; i++) {
    lst[i] = malloc(nsub * sizeof(int)); nlst = 0;
    for (int s = 0; s < nsub; s++) if (!(submask[s] >> i & 1)) lst[i][nlst++] = s;
  }
  // for the row in hand: the normals of the subsets without it, one array per coordinate, and their products with the row and with the direction
  double *qc[MAXR], *a = malloc(nlst * sizeof(double)), *b = malloc(nlst * sizeof(double)), *tt = malloc(nlst * sizeof(double));
  for (int j = 0; j < R; j++) qc[j] = malloc(nlst * sizeof(double));
  double smallest = cells_of_matrix(scratch);
  rebuild(scratch);
  long ntope = 0, expect = 0, c = 1;
  for (int x = 0; x < NS; x++) ntope += tope[x];
  for (int i = 0; i < R; i++) { expect += c; c = c * (N - 1 - i) / (i + 1); }
  printf("N %d R %d cells %ld (expected %ld) complete cells %ld simplices %d smallest |det| %.3g\n", N, R, ntope / 2, expect, hist[N] / 2, nsimp / 2, smallest);
  if (ntope != 2 * expect) return 1;
  time_t start = time(NULL);
  long moves = 0, accepted = 0, close = 0, odd = 0, best = hist[N] / 2, sweeps = 0, repaired = 0;
  memcpy(bestV, V, sizeof V);
  double energy = hist[N] / 2 + weight * (hist[N - 1] / 2);
  while (difftime(time(NULL), start) < seconds && hist[N] > 0) {
    long low = hist[N] / 2, step = 0;
    while (step < sweep && hist[N] > 0) {
      int i = rnd() % N;
      refresh(i);
      for (int k = 0; k < nlst; k++) {
        const double *q = cof + (long)lst[i][k] * R;
        for (int j = 0; j < R; j++) qc[j][k] = q[j];
        a[k] = dot(q, V[i]);
      }
      for (int c = 0; c < center; c++) {
        int n1 = -1; double d1 = INFINITY, d2 = INFINITY, qn[MAXR], len = 0;
        for (int k = 0; k < nlst; k++) { double x = fabs(a[k]); if (x < d1) { d2 = d1; d1 = x; n1 = k; } else if (x < d2) d2 = x; }
        double delta = 0.5 * (d2 - d1);
        if (n1 < 0 || !(delta > 0) || !(delta < INFINITY)) break;
        if (a[n1] < 0) delta = -delta;
        for (int j = 0; j < R; j++) { qn[j] = delta * qc[j][n1]; V[i][j] += qn[j]; len += V[i][j] * V[i][j]; }
        len = 1 / sqrt(len);
        for (int j = 0; j < R; j++) { const double *q = qc[j]; double x = qn[j]; for (int k = 0; k < nlst; k++) a[k] += q[k] * x; }
        for (int k = 0; k < nlst; k++) a[k] *= len;
        for (int j = 0; j < R; j++) V[i][j] *= len;
        ver[i]++;
      }
      for (int rep = 0; rep < repeat && step < sweep && hist[N] > 0; rep++, step++) {
        double temperature = tstart * pow(tend / tstart, (double)step / sweep), w[MAXR], t1 = INFINITY, t2 = INFINITY;
        int k1 = -1;
        for (int j = 0; j < R; j++) w[j] = gauss();
        crossing_times(nlst, qc, w, a, b, tt);
        for (int k = 0; k < nlst; k++) {
          if (tt[k] < t1) { t2 = t1; t1 = tt[k]; k1 = k; } else if (tt[k] < t2) t2 = tt[k];
        }
        moves++;
        if (k1 < 0) continue;
        double tn = t2 < INFINITY ? 0.5 * (t1 + t2) : 2 * t1;
        if (!(tn - t1 > 1e-7 * tn)) { close++; continue; }
        int d = submask[lst[i][k1]];
        const double *p = cof + (long)lst[i][k1] * R;
        double v[MAXR];
        for (int j = 0; j < R; j++) v[j] = V[i][j] + t1 * w[j];
        int x = simplex_before(i, d, v, w, p);
        if (!tope[x] || deg[x] != R || facet_mask(x) != (d | 1 << i)) { odd++; continue; }
        int y = mutate(x);
        double e2 = hist[N] / 2 + weight * (hist[N - 1] / 2);
        if (e2 <= energy || unif() < exp((energy - e2) / temperature)) {
          energy = e2; accepted++;
          double s = 0;
          for (int j = 0; j < R; j++) { V[i][j] += tn * w[j]; s += V[i][j] * V[i][j]; }
          s = 1 / sqrt(s);
          for (int j = 0; j < R; j++) V[i][j] *= s;
          for (int k = 0; k < nlst; k++) a[k] = s * (a[k] + tn * b[k]);
          ver[i]++;
          if (hist[N] / 2 < low) {
            low = hist[N] / 2;
            if (low < best) { best = low; memcpy(bestV, V, sizeof V); }
          }
        } else mutate(y);
      }
    }
    sweeps++;
    smallest = cells_of_matrix(scratch);
    long bad = 0;
    for (int x = 0; x < NS; x++) bad += scratch[x] != tope[x];
    if (bad) { repaired++; rebuild(scratch); energy = hist[N] / 2 + weight * (hist[N - 1] / 2); }
    printf("sweep %ld moves %ld accepted %ld close %ld odd %ld seconds %.0f: lowest %ld, now %ld, best %ld, simplices %d, differences %ld, smallest |det| %.3g\n",
           sweeps, moves, accepted, close, odd, difftime(time(NULL), start), low, hist[N] / 2, best, nsimp / 2, bad, smallest);
    fflush(stdout);
    if (state) { save_matrix(state, "cur", V); save_matrix(state, "best", bestV); }
  }
  if (hist[N] == 0) {
    smallest = cells_of_matrix(scratch);
    long bad = 0;
    for (int x = 0; x < NS; x++) bad += scratch[x] != tope[x];
    printf("%s after %ld moves, differences %ld, smallest |det| %.3g\n", bad ? "not confirmed" : "FOUND", moves, bad, smallest);
    print_matrix(V);
    return bad ? 1 : 0;
  }
  printf("not found: best %ld after %ld moves, repaired %ld\n", best, moves, repaired);
  print_matrix(bestV);
  return 3;
}
