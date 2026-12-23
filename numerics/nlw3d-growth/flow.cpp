// Flow of P' = lam P + x N, u' = -x N/lam (u = F - P/lam, y = ln x) for the odd Fourier modes, ETDRK4 with ns steps on each segment,
// together with its exact derivative with respect to the entry state. N = C (1-x)^{-6 mu} F^7 + cp (1-x)^{-2} F (Galerkin projection).
// Build: g++ -O3 -march=native -ffast-math -shared -fPIC flow.cpp -o flow.so
#include <cmath>
#include <complex>
#include <cstring>
#include <vector>
using namespace std;
typedef complex<double> cd;
typedef vector<double> V;

static cd phi1(cd z) { return (exp(z) - 1.) / z; }
static cd phi2(cd z) { return (exp(z) - 1. - z) / (z * z); }
static cd phi3(cd z) { return (exp(z) - 1. - z - z * z / 2.) / (z * z * z); }

struct Diag {  // diagonal complex matrix acting on (re[0..M), im[0..M))
  V r, i;
  Diag(int M) : r(M), i(M) {}
};

struct Work {
  int M, NT, nc;
  double mu, C, cp;
  V ct, st, c2, s2;            // cos, sin of (2m+1) theta_t; cos, sin of 2 l theta_t
  V v, g, Q;
  Work(int M_, int nc_, double mu_, double C_, double cp_) : M(M_), NT(8 * M_ + 2), nc(nc_), mu(mu_), C(C_), cp(cp_), ct(M_ * NT), st(M_ * NT), c2(2 * M_ * NT), s2(2 * M_ * NT), v(NT), g(NT), Q(4 * M_ * M_) {
    for (int t = 0; t < NT; t++) {
      double th = M_PI * t / NT;
      for (int m = 0; m < M; m++) ct[m * NT + t] = cos((2 * m + 1) * th), st[m * NT + t] = sin((2 * m + 1) * th);
      for (int l = 0; l < 2 * M; l++) c2[l * NT + t] = cos(2 * l * th), s2[l * NT + t] = sin(2 * l * th);
    }
  }
  // N(F) and, if d != 0, D = N'(F) d for nc columns of length 2M
  void rhs(const double* F, double y, double* N, const double* d, double* D) {
    double x = exp(y), s = -expm1(y), is = pow(s, -mu), pt = cp * x / (s * s);
    fill(v.begin(), v.end(), 0.);
    for (int m = 0; m < M; m++) {
      double a = 2 * F[m], b = -2 * F[M + m];
      const double *c = &ct[m * NT], *q = &st[m * NT];
      for (int t = 0; t < NT; t++) v[t] += a * c[t] + b * q[t];
    }
    for (int t = 0; t < NT; t++) {
      double h = v[t] * is, h2 = h * h;
      g[t] = C * x * h2 * h2 * h2 / NT;
    }
    for (int m = 0; m < M; m++) {
      const double *c = &ct[m * NT], *q = &st[m * NT];
      double a = 0, b = 0;
      for (int t = 0; t < NT; t++) a += g[t] * v[t] * c[t], b -= g[t] * v[t] * q[t];
      N[m] = a + pt * F[m];
      N[M + m] = b + pt * F[M + m];
    }
    if (!d) return;
    V wr(2 * M), wi(2 * M);
    for (int l = 0; l < 2 * M; l++) {
      const double *c = &c2[l * NT], *q = &s2[l * NT];
      double a = 0, b = 0;
      for (int t = 0; t < NT; t++) a += g[t] * c[t], b -= g[t] * q[t];
      wr[l] = 7 * a;
      wi[l] = 7 * b;
    }
    int n = 2 * M;
    for (int b = 0; b < M; b++)
      for (int a = 0; a < M; a++) {  // column b, row a
        double ar = wr[abs(a - b)], ai = a >= b ? wi[a - b] : -wi[b - a], br = wr[a + b + 1], bi = wi[a + b + 1];
        Q[b * n + a] = ar + br;
        Q[b * n + M + a] = ai + bi;
        Q[(M + b) * n + a] = bi - ai;
        Q[(M + b) * n + M + a] = ar - br;
      }
    for (int a = 0; a < n; a++) Q[a * n + a] += pt;
    for (int c = 0; c < nc; c++) {
      const double* e = d + c * n;
      double* r = D + c * n;
      for (int a = 0; a < n; a++) r[a] = 0;
      int j = 0;
      for (; j + 3 < n; j += 4) {
        double e0 = e[j], e1 = e[j + 1], e2 = e[j + 2], e3 = e[j + 3];
        const double *q0 = &Q[j * n], *q1 = q0 + n, *q2 = q1 + n, *q3 = q2 + n;
        for (int a = 0; a < n; a++) r[a] += e0 * q0[a] + e1 * q1[a] + e2 * q2[a] + e3 * q3[a];
      }
      for (; j < n; j++)
        for (int a = 0; a < n; a++) r[a] += e[j] * Q[j * n + a];
    }
  }
};

// out = sum of diag * in (complex) over up to 4 terms, for nc columns
static inline void cmul(int M, int nc, const Diag& A, const double* a, double* o, bool add) {
  for (int c = 0; c < nc; c++) {
    const double *p = a + 2 * M * c, *q = p + M;
    double *r = o + 2 * M * c, *s = r + M;
    if (add)
      for (int m = 0; m < M; m++) {
        double u = A.r[m] * p[m] - A.i[m] * q[m], w = A.r[m] * q[m] + A.i[m] * p[m];
        r[m] += u;
        s[m] += w;
      }
    else
      for (int m = 0; m < M; m++) {
        double u = A.r[m] * p[m] - A.i[m] * q[m], w = A.r[m] * q[m] + A.i[m] * p[m];
        r[m] = u;
        s[m] = w;
      }
  }
}

extern "C" void flow(int M, int nseg, int ns, const double* ya, const double* yb, double kap, double w, double mu, double C, double cp, double* F, double* P, int nc, double* dF, double* dP, double* kY, double* kF, double* kP) {
  // F, P: nseg x 2M (re, im); dF, dP: nseg x nc x 2M; keep arrays: nseg x ns (x 2M), may be null
  Work W(M, nc, mu, C, cp);
  int n = 2 * M, nn = n * max(nc, 1);
  vector<Diag> D(8, Diag(M));  // 0 e2, 1 e1, 2 r, 3 b1, 4 b2, 5 b3, 6 -h/2/lam, 7 1/lam
  Diag h6(M);
  for (int j = 0; j < nseg; j++) {
    double h = (yb[j] - ya[j]) / ns;
    auto set = [&](Diag& d, int m, cd z) { d.r[m] = z.real(), d.i[m] = z.imag(); };
    for (int m = 0; m < M; m++) {
      cd lam(1 - kap, -(2 * m + 1) * w), z = h * lam;
      set(D[0], m, exp(z / 2.));
      set(D[1], m, exp(z));
      set(D[2], m, h / 2 * phi1(z / 2.));
      set(D[3], m, h * (phi1(z) - 3. * phi2(z) + 4. * phi3(z)));
      set(D[4], m, 2 * h * (phi2(z) - 2. * phi3(z)));
      set(D[5], m, h * (4. * phi3(z) - phi2(z)));
      set(D[6], m, -h / 2 / lam);
      set(D[7], m, 1. / lam);
      set(h6, m, -h / 6 / lam);
    }
    V u(n), p(n), a(n), pa(n), pb(n), pc(n), ua(n), f(n), n1(n), n2(n), n3(n), n4(n), e(n);
    V du(nn), dp(nn), dpa(nn), dua(nn), dq(nn), du2(nn), df(nn), d1(nn), d2(nn), d3(nn), d4(nn), de(nn);
    memcpy(p.data(), P + j * n, n * 8);
    cmul(M, 1, D[7], p.data(), e.data(), false);
    for (int i = 0; i < n; i++) u[i] = F[j * n + i] - e[i];
    if (nc) {
      memcpy(dp.data(), dP + (size_t)j * nn, nn * 8);
      cmul(M, nc, D[7], dp.data(), de.data(), false);
      for (int i = 0; i < nn; i++) du[i] = dF[(size_t)j * nn + i] - de[i];
    }
    for (int it = 0; it < ns; it++) {
      double y = ya[j] + it * h;
      auto full = [&](const V& uu, const V& pp, V& o, int k) {  // F = u + p/lam
        memcpy(o.data(), uu.data(), n * k * 8);
        cmul(M, k, D[7], pp.data(), o.data(), true);
      };
      full(u, p, f, 1);
      if (kY) {
        kY[j * ns + it] = y;
        memcpy(kF + (size_t)(j * ns + it) * n, f.data(), n * 8);
        memcpy(kP + (size_t)(j * ns + it) * n, p.data(), n * 8);
      }
      if (nc) full(du, dp, df, nc);
      W.rhs(f.data(), y, n1.data(), nc ? df.data() : 0, d1.data());
      auto stage = [&](const V& u0, const V& p0, const V& nl, V& uo, V& po, int k) {  // po = e2 p0 + r nl, uo = u0 - h/2/lam nl
        cmul(M, k, D[0], p0.data(), po.data(), false);
        cmul(M, k, D[2], nl.data(), po.data(), true);
        memcpy(uo.data(), u0.data(), n * k * 8);
        cmul(M, k, D[6], nl.data(), uo.data(), true);
      };
      stage(u, p, n1, ua, pa, 1);
      full(ua, pa, f, 1);
      if (nc) stage(du, dp, d1, dua, dpa, nc), full(dua, dpa, df, nc);
      W.rhs(f.data(), y + h / 2, n2.data(), nc ? df.data() : 0, d2.data());
      stage(u, p, n2, a, pb, 1);
      full(a, pb, f, 1);
      if (nc) stage(du, dp, d2, du2, dq, nc), full(du2, dq, df, nc);
      W.rhs(f.data(), y + h / 2, n3.data(), nc ? df.data() : 0, d3.data());
      for (int i = 0; i < n; i++) e[i] = 2 * n3[i] - n1[i];
      stage(ua, pa, e, a, pc, 1);
      full(a, pc, f, 1);
      if (nc) {
        for (int i = 0; i < nn; i++) de[i] = 2 * d3[i] - d1[i];
        stage(dua, dpa, de, du2, dq, nc), full(du2, dq, df, nc);
      }
      W.rhs(f.data(), y + h, n4.data(), nc ? df.data() : 0, d4.data());
      auto last = [&](V& uu, V& pp, V& m1, V& m2, V& m3, V& m4, V& t, V& o, int k) {
        int N = n * k;
        for (int i = 0; i < N; i++) t[i] = m2[i] + m3[i];
        cmul(M, k, D[1], pp.data(), o.data(), false);
        cmul(M, k, D[3], m1.data(), o.data(), true);
        cmul(M, k, D[4], t.data(), o.data(), true);
        cmul(M, k, D[5], m4.data(), o.data(), true);
        for (int i = 0; i < N; i++) t[i] = m1[i] + 2 * t[i] + m4[i];
        cmul(M, k, h6, t.data(), uu.data(), true);
        pp.swap(o);
      };
      last(u, p, n1, n2, n3, n4, e, pc, 1);
      if (nc) last(du, dp, d1, d2, d3, d4, de, dq, nc);
    }
    cmul(M, 1, D[7], p.data(), e.data(), false);
    for (int i = 0; i < n; i++) F[j * n + i] = u[i] + e[i], P[j * n + i] = p[i];
    if (nc) {
      cmul(M, nc, D[7], dp.data(), de.data(), false);
      for (int i = 0; i < nn; i++) dF[(size_t)j * nn + i] = du[i] + de[i];
      memcpy(dP + (size_t)j * nn, dp.data(), nn * 8);
    }
  }
}
