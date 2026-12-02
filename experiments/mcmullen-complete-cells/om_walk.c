// om_walk MATRIX SECONDS SEED [SWEEP] [WEIGHT] [TSTART] [TEND]
//
// Random walk on the uniform oriented matroids of rank R on N elements, looking for one with no
// complete cell. MATRIX is a text file: "N R", then N rows of R numbers; its rows span the start
// (a realizable matroid: the arrangement of the N hyperplanes with these normals).
//
// A sign vector X in {+,-}^N is stored as an N-bit mask (bit e set = positive at e). The state is
// the set of topes (the cells of the arrangement, each with its opposite) and the chirotope.
//   - X is a tope exactly when no circuit conforms to X or to -X.
//   - Element e bounds the tope X exactly when X with bit e flipped is a tope; deg[X] counts these.
//   - A tope with R bounding elements B is a simplex. The mutation at that simplex replaces the
//     topes X, -X by X ^ B, -(X ^ B) and flips the sign of the basis B; the result is again a
//     uniform oriented matroid. This is the only move.
//   - A complete cell is a tope with deg = N.
// The walk is a simulated annealing on  #(deg = N) + WEIGHT * #(deg = N-1),  in sweeps of SWEEP
// moves with the temperature falling from TSTART to TEND. After every sweep the program rebuilds
// the topes from the chirotope through the circuits and checks the three-term Grassmann-Pluecker
// relations, and stops with an error if either disagrees with the state it maintains.
// On success it prints "FOUND" and the chirotope: one sign for each basis, bases in increasing
// order of their bit masks. Otherwise it prints the chirotope with the fewest complete cells it saw.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 20
static int N, R, NS, ALL;
static unsigned char *tope, *deg;
static signed char *chi, *bestchi;
static long hist[MAXN + 1];
static int *simp, nsimp, *where;
static uint64_t rng_state;

static uint64_t rnd(void) {
  rng_state ^= rng_state >> 12; rng_state ^= rng_state << 25; rng_state ^= rng_state >> 27;
  return rng_state * 2685821657736338717ULL;
}
static double unif(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static void list_add(int x) { where[x] = nsimp; simp[nsimp++] = x; }
static void list_del(int x) { int p = where[x], y = simp[--nsimp]; simp[p] = y; where[y] = p; where[x] = -1; }

static void enter(int x) { hist[deg[x]]++; if (deg[x] == R) list_add(x); }
static void leave(int x) { hist[deg[x]]--; if (deg[x] == R) list_del(x); }

// make x a tope (v = 1) or remove it (v = -1), keeping deg, hist and the list of simplices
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

// the mutation at the simplex x; returns the new simplex
static int mutate(int x) {
  int b = facet_mask(x), y = x ^ b;
  toggle(x, -1); toggle(ALL ^ x, -1);
  toggle(y, 1); toggle(ALL ^ y, 1);
  chi[b] = -chi[b];
  return y;
}

static double det(double m[MAXN][MAXN], int n) {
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

// marks in out[] every sign vector that is a tope of the chirotope chi
static void topes_from_chirotope(unsigned char *out) {
  memset(out, 1, NS);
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
}

// number of violated three-term Grassmann-Pluecker relations
static long gp_violations(void) {
  long bad = 0;
  for (int a = 0; a < NS; a++) {
    if (__builtin_popcount(a) != R - 2) continue;
    int rest[MAXN], m = 0;
    for (int e = 0; e < N; e++) if (!(a >> e & 1)) rest[m++] = e;
    for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) for (int k = j + 1; k < m; k++) for (int l = k + 1; l < m; l++) {
      int p = 1 << rest[i], q = 1 << rest[j], s = 1 << rest[k], t = 1 << rest[l];
      int s1 = chi[a | p | q] * chi[a | s | t], s2 = -chi[a | p | s] * chi[a | q | t], s3 = chi[a | p | t] * chi[a | q | s];
      if (s1 == s2 && s2 == s3) bad++;
    }
  }
  return bad;
}

static long check_state(void) {
  unsigned char *t = malloc(NS);
  topes_from_chirotope(t);
  long bad = 0;
  for (int x = 0; x < NS; x++) bad += t[x] != tope[x];
  free(t);
  return bad + gp_violations();
}

static void print_chirotope(const signed char *c) {
  for (int b = 0; b < NS; b++) if (__builtin_popcount(b) == R) putchar(c[b] > 0 ? '+' : '-');
  putchar('\n');
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: om_walk MATRIX SECONDS SEED [SWEEP] [WEIGHT] [TSTART] [TEND]\n"); return 2; }
  FILE *f = fopen(argv[1], "r");
  if (!f || fscanf(f, "%d %d", &N, &R) != 2 || N > MAXN || R >= N) return 2;
  double v[MAXN][MAXN];
  for (int i = 0; i < N; i++) for (int j = 0; j < R; j++) if (fscanf(f, "%lf", &v[i][j]) != 1) return 2;
  fclose(f);
  double seconds = atof(argv[2]);
  rng_state = 88172645463325252ULL ^ (strtoull(argv[3], NULL, 10) * 0x9E3779B97F4A7C15ULL);
  for (int i = 0; i < 20; i++) rnd();
  long sweep = argc > 4 ? atol(argv[4]) : 2000000;
  double weight = argc > 5 ? atof(argv[5]) : 0.1, tstart = argc > 6 ? atof(argv[6]) : 1.0, tend = argc > 7 ? atof(argv[7]) : 0.05;
  NS = 1 << N; ALL = NS - 1;
  tope = calloc(NS, 1); deg = calloc(NS, 1); chi = calloc(NS, 1); bestchi = calloc(NS, 1);
  simp = malloc(NS * sizeof(int)); where = malloc(NS * sizeof(int));
  for (int x = 0; x < NS; x++) where[x] = -1;
  double smallest = INFINITY;
  for (int b = 0; b < NS; b++) {
    if (__builtin_popcount(b) != R) continue;
    double m[MAXN][MAXN]; int i = 0;
    for (int e = 0; e < N; e++) if (b >> e & 1) { for (int j = 0; j < R; j++) m[i][j] = v[e][j]; i++; }
    double d = det(m, R);
    if (d == 0) { fprintf(stderr, "the rows are not in general position\n"); return 2; }
    chi[b] = d > 0 ? 1 : -1;
    if (fabs(d) < smallest) smallest = fabs(d);
  }
  unsigned char *t0 = malloc(NS);
  topes_from_chirotope(t0);
  long ntope = 0;
  for (int x = 0; x < NS; x++) if (t0[x]) { ntope++; toggle(x, 1); }
  free(t0);
  long expect = 0, c = 1;
  for (int i = 0; i < R; i++) { expect += c; c = c * (N - 1 - i) / (i + 1); }
  printf("N %d R %d topes %ld (expected %ld) complete cells %ld simplices %d state check %ld smallest |det| %.3g\n", N, R, ntope / 2, expect, hist[N] / 2, nsimp / 2, check_state(), smallest);
  if (ntope != 2 * expect) return 1;
  time_t start = time(NULL);
  long moves = 0, best = hist[N] / 2, sweeps = 0;
  memcpy(bestchi, chi, NS);
  double energy = hist[N] / 2 + weight * (hist[N - 1] / 2);
  while (difftime(time(NULL), start) < seconds && hist[N] > 0) {
    long low = hist[N] / 2;
    for (long step = 0; step < sweep && hist[N] > 0; step++) {
      if (nsimp == 0) { fprintf(stderr, "no simplex left\n"); return 1; }
      double temperature = tstart * pow(tend / tstart, (double)step / sweep);
      int x = simp[rnd() % nsimp];
      int y = mutate(x);
      moves++;
      double e2 = hist[N] / 2 + weight * (hist[N - 1] / 2);
      if (e2 <= energy || unif() < exp((energy - e2) / temperature)) energy = e2;
      else mutate(y);
      if (hist[N] / 2 < low) {
        low = hist[N] / 2;
        if (low < best) { best = low; memcpy(bestchi, chi, NS); }
      }
    }
    sweeps++;
    long bad = check_state();
    printf("sweep %ld moves %ld seconds %.0f: lowest %ld, now %ld, best %ld, simplices %d, state check %ld\n",
           sweeps, moves, difftime(time(NULL), start), low, hist[N] / 2, best, nsimp / 2, bad);
    fflush(stdout);
    if (bad) return 1;
  }
  if (hist[N] == 0) {
    long bad = check_state();
    printf("FOUND after %ld moves, state check %ld; cells by number of facets:", moves, bad);
    for (int k = 0; k <= N; k++) printf(" %ld", hist[k] / 2);
    printf("\n");
    print_chirotope(chi);
    return bad ? 1 : 0;
  }
  printf("not found: best %ld after %ld moves\n", best, moves);
  print_chirotope(bestchi);
  return 3;
}
