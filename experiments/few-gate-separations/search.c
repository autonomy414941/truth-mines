// Exhaustive search on 6 variables for XOR-AND circuits with T AND gates whose
// quadratic outputs span T-D dimensions and need more than T gates in a quadratic circuit.
// D is the dimension of the span of the nonquadratic parts of the gates.
//
//   ./search T [log2 of hash table size] [D]   search all circuits with T gates (D is 1 or 2)
//   ./search control < gates.txt               extend one given circuit by a last gate
//   ./search cost FORM...                      least number of quadratic gates for the span of
//                                              h independent forms, as h+1 or less, h+2, or more
//                                              (a form is a hex mask over x1x2, x1x3, x2x3, x1x4, ...)
//
// A space is the span, modulo affine functions, of the gates chosen so far. Gate 1 is x1*x2
// without loss of generality. Spaces at levels 2 and 3 are reduced under the affine
// substitutions that keep the plane <x1,x2> of linear forms.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
typedef uint64_t u64;
#define MAXK 5
static u64 LOWM, QUADM, HIGHM;
static int qidx[64];
static uint8_t isdec[1 << 15];
static int declist[652], ndec;
static u64 AFF[128];
static int NG; static uint8_t PERM[40][64];
static int D = 1;

static inline u64 mobius(u64 f) {
  f ^= (f & 0x5555555555555555ULL) << 1;
  f ^= (f & 0x3333333333333333ULL) << 2;
  f ^= (f & 0x0F0F0F0F0F0F0F0FULL) << 4;
  f ^= (f & 0x00FF00FF00FF00FFULL) << 8;
  f ^= (f & 0x0000FFFF0000FFFFULL) << 16;
  f ^= (f & 0x00000000FFFFFFFFULL) << 32;
  return f;
}
static inline int compactq(u64 anf) {
  int r = 0; u64 q = anf & QUADM;
  while (q) { int b = __builtin_ctzll(q); r |= 1 << qidx[b]; q &= q - 1; }
  return r;
}
typedef struct { int k; u64 v[MAXK]; u64 gp[MAXK], gq[MAXK]; } Space;

static int rref_insert(u64 *v, int k, u64 x) {
  for (int i = 0; i < k; i++) { int p = 63 - __builtin_clzll(v[i]); if ((x >> p) & 1) x ^= v[i]; }
  if (!x) return k;
  int p = 63 - __builtin_clzll(x);
  for (int i = 0; i < k; i++) if ((v[i] >> p) & 1) v[i] ^= x;
  int pos = 0; while (pos < k && v[pos] > x) pos++;
  for (int i = k; i > pos; i--) v[i] = v[i - 1];
  v[pos] = x; return k + 1;
}
static inline u64 reduce(const u64 *v, int k, u64 x) {
  for (int i = 0; i < k; i++) { int p = 63 - __builtin_clzll(v[i]); if ((x >> p) & 1) x ^= v[i]; }
  return x;
}
// Reduce the pair (nonquadratic part, full vector) by a basis of such pairs.
static inline void hreduce(const u64 *hh, const u64 *hv, int r, u64 *h, u64 *v) {
  for (int t = 0; t < r; t++) if ((*h ^ hh[t]) < *h) { *h ^= hh[t]; *v ^= hv[t]; }
}
// Split a space by nonquadratic parts. hh/hv receive a basis of the nonquadratic parts with the
// vectors that carry them; Pb receives the quadratic parts of the vectors without one.
// Returns the dimension of the span of the nonquadratic parts. T gates with dimension D leave
// T-D dimensions of quadratic outputs, and the search keeps only spaces with dimension <= D.
static int split(const Space *s, u64 *hh, u64 *hv, int *Pb, int *ph) {
  int r = 0, n = 0;
  for (int i = 0; i < s->k; i++) {
    u64 h = s->v[i] & HIGHM, v = s->v[i];
    hreduce(hh, hv, r, &h, &v);
    if (h) { hh[r] = h; hv[r] = v; r++; } else if (Pb) Pb[n++] = compactq(v);
  }
  if (ph) *ph = n;
  return r;
}
typedef struct { Space *a; size_t n, cap; u64 *tab; size_t tcap; } Set;
static u64 hkey(const Space *s) { u64 h = 1469598103934665603ULL; for (int i = 0; i < s->k; i++) { h ^= s->v[i]; h *= 1099511628211ULL; h ^= h >> 29; } return h; }
static void set_init(Set *S, size_t tcap) { S->n = 0; S->cap = 1024; S->a = malloc(S->cap * sizeof(Space)); S->tcap = tcap; S->tab = calloc(tcap, sizeof(u64)); }
static void set_free(Set *S) { free(S->a); free(S->tab); }
static void set_grow(Set *S) {
  size_t nt = S->tcap * 2; u64 *t = calloc(nt, sizeof(u64));
  for (size_t i = 0; i < S->n; i++) { size_t h = hkey(&S->a[i]) & (nt - 1); while (t[h]) h = (h + 1) & (nt - 1); t[h] = i + 1; }
  free(S->tab); S->tab = t; S->tcap = nt;
}
static long set_find(const Set *S, const Space *s) {
  size_t h = hkey(s) & (S->tcap - 1);
  while (S->tab[h]) { const Space *o = &S->a[S->tab[h] - 1]; if (o->k == s->k && !memcmp(o->v, s->v, s->k * sizeof(u64))) return (long)S->tab[h] - 1; h = (h + 1) & (S->tcap - 1); }
  return -1;
}
static int set_add(Set *S, const Space *s) {
  if (set_find(S, s) >= 0) return 0;
  if ((S->n + 1) * 2 > S->tcap) set_grow(S);
  if (S->n == S->cap) { S->cap *= 2; S->a = realloc(S->a, S->cap * sizeof(Space)); }
  S->a[S->n] = *s;
  size_t h = hkey(s) & (S->tcap - 1); while (S->tab[h]) h = (h + 1) & (S->tcap - 1);
  S->tab[h] = ++S->n; return 1;
}
static int elements(const Space *s, u64 *E) {
  int k = s->k; u64 b[MAXK];
  for (int i = 0; i < k; i++) b[i] = mobius(s->v[i]);
  int n = 0;
  // (p+1)*q = p*q + q, so adding the constant 1 to an input gives the same extended space.
  for (int c = 0; c < (1 << k); c++) { u64 g = 0; for (int i = 0; i < k; i++) if ((c >> i) & 1) g ^= b[i]; for (int a = 0; a < 64; a++) E[n++] = g ^ AFF[a]; }
  return n;
}
static void extend(const Set *in, Set *out) {
  #pragma omp parallel
  {
    Set loc; set_init(&loc, 1 << 16);
    u64 *E = malloc(sizeof(u64) * (128 << MAXK));
    #pragma omp for schedule(dynamic, 1)
    for (size_t si = 0; si < in->n; si++) {
      const Space *s = &in->a[si]; int ne = elements(s, E);
      u64 hh[MAXK], hv[MAXK]; int r = split(s, hh, hv, NULL, NULL);
      for (int i = 0; i < ne; i++) for (int j = i + 1; j < ne; j++) {
        u64 a = mobius(E[i] & E[j]); u64 h = a & HIGHM, v = a;
        hreduce(hh, hv, r, &h, &v);
        if (h && r == D) continue;
        u64 x = reduce(s->v, s->k, a & ~LOWM);
        if (!x) continue;
        Space t = *s; t.k = rref_insert(t.v, t.k, x); t.gp[s->k] = E[i]; t.gq[s->k] = E[j];
        set_add(&loc, &t);
      }
      if (loc.n > 2000000) {
        #pragma omp critical
        { for (size_t i = 0; i < loc.n; i++) set_add(out, &loc.a[i]); }
        set_free(&loc); set_init(&loc, 1 << 16);
      }
    }
    #pragma omp critical
    { for (size_t i = 0; i < loc.n; i++) set_add(out, &loc.a[i]); }
    set_free(&loc); free(E);
  }
}
static inline u64 subst(u64 tt, int g) { u64 r = 0; const uint8_t *p = PERM[g]; for (int x = 0; x < 64; x++) r |= ((tt >> p[x]) & 1ULL) << x; return r; }
static size_t uf_find(size_t *p, size_t x) { while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; } return x; }
// Close S under the generators and return one representative per orbit.
static void orbit_reps(Set *S, Set *out) {
  size_t pcap = S->n * 2 + 16; size_t *p = malloc(pcap * sizeof(size_t));
  for (size_t i = 0; i < S->n; i++) p[i] = i;
  for (size_t si = 0; si < S->n; si++) for (int g = 0; g < NG; g++) {
    Space t; t.k = 0; Space s = S->a[si];
    for (int r = 0; r < s.k; r++) t.k = rref_insert(t.v, t.k, mobius(subst(mobius(s.v[r]), g)) & ~LOWM);
    long f = set_find(S, &t);
    if (f < 0) {
      for (int r = 0; r < s.k; r++) { t.gp[r] = subst(s.gp[r], g); t.gq[r] = subst(s.gq[r], g); }
      set_add(S, &t); f = (long)S->n - 1;
      if (S->n > pcap) { pcap *= 2; p = realloc(p, pcap * sizeof(size_t)); }
      p[f] = f;
    }
    size_t a = uf_find(p, si), b = uf_find(p, (size_t)f); if (a != b) p[a] = b;
  }
  for (size_t i = 0; i < S->n; i++) if (uf_find(p, i) == i) set_add(out, &S->a[i]);
  free(p);
}
static inline int rank15(const int *v, int n) {
  int piv[16], r = 0;
  for (int i = 0; i < n; i++) { int x = v[i]; for (int t = 0; t < r; t++) if ((x ^ piv[t]) < x) x ^= piv[t]; if (x) piv[r++] = x; }
  return r;
}
// Is H (dim h) inside a space spanned by h+2 decomposable forms?
static int cheap2(const int *Hb, int h) {
  int nH = 1 << h, el[32];
  for (int c = 0; c < nH; c++) { int x = 0; for (int i = 0; i < h; i++) if ((c >> i) & 1) x ^= Hb[i]; el[c] = x; }
  for (int d1 = 0; d1 < ndec; d1++) {
    int X1[64], n1 = 0, dec1[64], nd1 = 0, inH = 0;
    for (int c = 0; c < nH; c++) if (el[c] == declist[d1]) inH = 1;
    if (inH) continue;
    for (int c = 0; c < nH; c++) { X1[n1++] = el[c]; X1[n1++] = el[c] ^ declist[d1]; }
    for (int c = 0; c < n1; c++) if (X1[c] && isdec[X1[c]]) dec1[nd1++] = X1[c];
    for (int d2 = d1 + 1; d2 < ndec; d2++) {
      // The decomposable forms in X1 + d2 are d2 + x; together with d2 they span x.
      int list[128], n = nd1;
      memcpy(list, dec1, nd1 * sizeof(int));
      for (int c = 0; c < n1; c++) if (isdec[X1[c] ^ declist[d2]]) list[n++] = X1[c];
      if (rank15(list, n) == h + 1) {
        int inX1 = 0; for (int c = 0; c < n1; c++) if (X1[c] == declist[d2]) inX1 = 1;
        if (!inX1) return 1;
      }
    }
  }
  return 0;
}
// Is H (dim h) inside a space spanned by h+1 decomposable forms?
static int cheap(const int *Hb, int h) {
  int nH = 1 << h, el[32], base[64], nb = 0;
  for (int c = 0; c < nH; c++) { int x = 0; for (int i = 0; i < h; i++) if ((c >> i) & 1) x ^= Hb[i]; el[c] = x; if (x && isdec[x]) base[nb++] = x; }
  int rb = rank15(base, nb);
  if (rb == h) return 1;
  for (int di = 0; di < ndec; di++) {
    int d = declist[di], n = nb, list[64];
    memcpy(list, base, nb * sizeof(int));
    for (int c = 0; c < nH; c++) if (isdec[el[c] ^ d]) list[n++] = el[c] ^ d;
    if (rank15(list, n) == h + 1) return 1;
  }
  return 0;
}
static u64 *HT; static size_t HTCAP;
static int ht_add(u64 key) { // concurrent insert; returns 1 if new
  size_t h = (key * 0x9E3779B97F4A7C15ULL) >> 20 & (HTCAP - 1);
  for (size_t probes = 0;; probes++) {
    if (probes == HTCAP) { fprintf(stderr, "hash table full; raise the second argument\n"); exit(1); }
    u64 cur = __atomic_load_n(&HT[h], __ATOMIC_RELAXED);
    if (cur == key) return 0;
    if (cur == 0) { u64 exp = 0; if (__atomic_compare_exchange_n(&HT[h], &exp, key, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return 1; if (exp == key) return 0; }
    h = (h + 1) & (HTCAP - 1);
  }
}
int main(int argc, char **argv) {
  int control = argc > 1 && !strcmp(argv[1], "control");
  int T = argc > 1 ? atoi(argv[1]) : 4;
  int htbits = argc > 2 ? atoi(argv[2]) : 26;
  int cost = argc > 1 && !strcmp(argv[1], "cost");
  if (argc > 3 && !cost) D = atoi(argv[3]);
  if (D < 1 || D > 2) { fprintf(stderr, "D must be 1 or 2\n"); return 1; }
  int qi = 0;
  for (int m = 0; m < 64; m++) { int pc = __builtin_popcount(m); if (pc <= 1) LOWM |= 1ULL << m; else if (pc == 2) { QUADM |= 1ULL << m; qidx[m] = qi++; } else HIGHM |= 1ULL << m; }
  u64 X[6] = {0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL, 0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL};
  for (int a = 0; a < 128; a++) { u64 f = (a & 64) ? ~0ULL : 0; for (int i = 0; i < 6; i++) if ((a >> i) & 1) f ^= X[i]; AFF[a] = f; }
  isdec[0] = 1;
  for (int u = 1; u < 64; u++) for (int v = u + 1; v < 64; v++) isdec[compactq(mobius(AFF[u] & AFF[v]))] = 1;
  for (int i = 1; i < (1 << 15); i++) if (isdec[i]) declist[ndec++] = i;
  for (int i = 0; i < 6; i++) for (int j = -1; j < 6; j++) {
    if (j == i) continue;
    if (j >= 0 && i < 2 && j >= 2) continue;
    for (int x = 0; x < 64; x++) PERM[NG][x] = j < 0 ? x ^ (1 << i) : x ^ (((x >> j) & 1) << i);
    NG++;
  }
  fprintf(stderr, "decomposable forms: %d, generators: %d\n", ndec, NG);
  Set cur; set_init(&cur, 1 << 10);
  Space s1; memset(&s1, 0, sizeof s1); s1.k = rref_insert(s1.v, 0, mobius(X[0] & X[1]) & ~LOWM); s1.gp[0] = X[0]; s1.gq[0] = X[1];
  if (cost) { // quadratic cost class of the span of the given forms
    int Hb[MAXK], h = 0;
    for (int i = 2; i < argc && h < MAXK; i++) Hb[h++] = (int)strtol(argv[i], NULL, 16);
    printf("%s\n", cheap(Hb, h) ? "at most h+1" : cheap2(Hb, h) ? "h+2" : "more than h+2");
    return 0;
  }
  if (control) { // parent space read from stdin: one "p q" pair of hex truth tables per gate
    Space s; memset(&s, 0, sizeof s); unsigned long long p, q; int k = 0;
    while (scanf("%llx %llx", &p, &q) == 2) {
      u64 x = reduce(s.v, s.k, mobius((u64)p & (u64)q) & ~LOWM);
      if (!x) { fprintf(stderr, "gate %d adds nothing\n", k + 1); return 1; }
      s.k = rref_insert(s.v, s.k, x); s.gp[k] = p; s.gq[k] = q; k++;
    }
    u64 hh[MAXK], hv[MAXK]; D = split(&s, hh, hv, NULL, NULL);
    set_add(&cur, &s); T = k + 1;
  } else set_add(&cur, &s1);
  for (int k = 2; k < T && !control; k++) {
    Set nxt; set_init(&nxt, 1 << 16);
    double t0 = omp_get_wtime();
    extend(&cur, &nxt);
    fprintf(stderr, "level %d: %zu spaces (%.1fs)\n", k, nxt.n, omp_get_wtime() - t0);
    if (k == 2 || k == 3) {
      Set r; set_init(&r, 1 << 10); t0 = omp_get_wtime(); orbit_reps(&nxt, &r);
      fprintf(stderr, "level %d: closure %zu spaces, %zu orbits (%.1fs)\n", k, nxt.n, r.n, omp_get_wtime() - t0);
      set_free(&nxt); nxt = r;
    }
    set_free(&cur); cur = nxt;
  }
  HTCAP = 1ULL << htbits; HT = calloc(HTCAP, sizeof(u64));
  size_t nH = 0, nsep = 0, nfinal = 0; double t0 = omp_get_wtime();
  #pragma omp parallel reduction(+:nH,nsep,nfinal)
  {
    u64 *E = malloc(sizeof(u64) * (128 << MAXK));
    #pragma omp for schedule(dynamic, 16)
    for (size_t si = 0; si < cur.n; si++) {
      const Space *s = &cur.a[si];
      u64 hh[MAXK], hv[MAXK]; int Pb[MAXK], ph = 0;
      // A last gate with a new nonquadratic part adds no quadratic output. The parent then
      // already gives the same outputs with T-1 gates: a case of the search with one gate
      // fewer, or of T-1 quadratic gates (PROOF.md, section 6) when all gates are quadratic.
      if (split(s, hh, hv, Pb, &ph) != D) continue;
      int ne = elements(s, E);
      for (int i = 0; i < ne; i++) for (int j = i + 1; j < ne; j++) {
        u64 a = mobius(E[i] & E[j]);
        u64 x = reduce(s->v, s->k, a & ~LOWM);
        if (!x) continue;
        u64 h = x & HIGHM, v = x;
        hreduce(hh, hv, D, &h, &v);
        if (h) continue;
        int Hb[MAXK]; memcpy(Hb, Pb, ph * sizeof(int));
        Hb[ph] = compactq(v);
        if (rank15(Hb, ph + 1) != T - D) continue;
        nfinal++;
        int rr[MAXK], r = 0; // canonical key of H
        for (int t = 0; t <= ph; t++) { int y = Hb[t]; for (int q = 0; q < r; q++) if ((y ^ rr[q]) < y) y ^= rr[q]; if (!y) continue; for (int q = 0; q < r; q++) if ((rr[q] ^ y) < rr[q]) rr[q] ^= y; rr[r++] = y; }
        for (int q = 0; q < r; q++) for (int w = q + 1; w < r; w++) if (rr[w] > rr[q]) { int tmp = rr[q]; rr[q] = rr[w]; rr[w] = tmp; }
        u64 key = 1;
        if (r <= 4) for (int q = 0; q < r; q++) key = (key << 15) | (u64)rr[q];
        else for (int q = 0; q < r; q++) key = (key ^ (u64)rr[q]) * 0x100000001B3ULL + 0x9E3779B97F4A7C15ULL; // a hash: five rows do not fit in 64 bits
        if (!key) key = 1; // 0 marks an empty slot
        if (!ht_add(key)) continue;
        nH++;
        if (!cheap(Hb, ph + 1) && (D == 1 || !cheap2(Hb, ph + 1))) {
          nsep++;
          #pragma omp critical
          {
            printf("SEPARATION H ="); for (int q = 0; q < r; q++) printf(" %04x", rr[q]); printf("\n");
            for (int g = 0; g < s->k; g++) printf("  gate %d: p=%016llx q=%016llx\n", g + 1, (unsigned long long)s->gp[g], (unsigned long long)s->gq[g]);
            printf("  gate %d: p=%016llx q=%016llx\n", s->k + 1, (unsigned long long)E[i], (unsigned long long)E[j]);
            fflush(stdout);
          }
        }
      }
    }
    free(E);
  }
  printf("T=%d D=%d parents=%zu final=%zu distinct H=%zu separations=%zu (%.1fs)\n", T, D, cur.n, nfinal, nH, nsep, omp_get_wtime() - t0);
  return 0;
}
