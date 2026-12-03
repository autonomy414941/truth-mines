// Exact all-state evaluator for the windowed contact-process edge certificate.
// The mathematics and the exactness argument are in README.md.
//
// State s = x + 2^m y (M = m + n bits, bit i-1 = site i behind the tip).
// For every state the engine computes the integer
//   val(s) = den*D * (generator applied to edge + N/D)(s),   N(x,y) = U[x].V[y] + f[x],
// and returns the maximum together with the smallest state attaining it.
//
// States with x != 0 are handled by exact binary64 matrix products of digit tables
// prepared in verify.py; states with x == 0 are evaluated directly in __int128.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <vector>

#include <omp.h>

namespace {

using i64 = std::int64_t;
using u64 = std::uint64_t;
using i128 = __int128;

#if defined(__AVX512F__)
constexpr int VL = 8;
constexpr int MR = 12;
#else
constexpr int VL = 4;
constexpr int MR = 6;
#endif
constexpr int NV = 2;
constexpr int NR = NV * VL;  // columns per micro tile
constexpr int CB = 128;      // columns per work item
static_assert(CB % NR == 0, "column block must be a multiple of the micro tile");

typedef double vd __attribute__((vector_size(VL * sizeof(double))));

// C[i][j] = sum_k A[k][i] * B[k][j] with A packed [K][MR] and B packed [K][NR].
// The caller guarantees sum_k max|A[k][.]| * max|B[k][.]| < 2^52 for integer-valued
// A and B, so every product and every partial sum, in any order and with or without
// fused multiply-add, is an integer below 2^53 in magnitude and therefore exact.
inline void micro_kernel(int K, const double* __restrict A, const double* __restrict B,
                         double* __restrict C) {
  vd acc[MR][NV];
  for (int i = 0; i < MR; ++i)
    for (int v = 0; v < NV; ++v) acc[i][v] = vd{};
  for (int k = 0; k < K; ++k) {
    vd b[NV];
    for (int v = 0; v < NV; ++v) std::memcpy(&b[v], B + (size_t)k * NR + v * VL, sizeof(vd));
#pragma GCC unroll 16
    for (int i = 0; i < MR; ++i) {
      const double a = A[(size_t)k * MR + i];
      for (int v = 0; v < NV; ++v) acc[i][v] += a * b[v];
    }
  }
  for (int i = 0; i < MR; ++i)
    for (int v = 0; v < NV; ++v) std::memcpy(C + i * NR + v * VL, &acc[i][v], sizeof(vd));
}

struct Ctx {
  int m, n, r, M, K, nP, nQ, beta, gamma;
  i64 lam, den, D;
  u64 X, Y, FULL;
  const double* PT;  // [5][nP][X][r]: A'_0, A'_1, U, lam*U, den*U (balanced digits)
  const double* QT;  // [3][nQ][Y][r]: V, B_0, B_1 (balanced digits)
  const i64 *U, *V, *f, *Arow;  // raw tables; Arow is [2][X]
};

inline const double* ptab(const Ctx& c, int tbl, int p, u64 x) {
  return c.PT + (((size_t)tbl * c.nP + p) * c.X + x) * c.r;
}
inline const double* qtab(const Ctx& c, int tbl, int q, u64 y) {
  return c.QT + (((size_t)tbl * c.nQ + q) * c.Y + y) * c.r;
}

inline i128 numerator(const Ctx& c, u64 s) {
  const u64 x = s & (c.X - 1), y = s >> c.m;
  const i64* u = c.U + x * c.r;
  const i64* v = c.V + y * c.r;
  i128 acc = c.f[x];
  for (int k = 0; k < c.r; ++k) acc += (i128)u[k] * v[k];
  return acc;
}

// Direct evaluation from the bit-level jump rules (no factorisation, no digits).
i128 direct_value(const Ctx& c, u64 s) {
  const int M = c.M;
  const u64 FULL = c.FULL;
  const i128 Ns = numerator(c, s);
  i128 tot = 0;
  const u64 s1 = ((s << 1) | 1) & FULL;  // birth right of the tip
  tot += (i128)c.lam * ((i128)c.D + numerator(c, s1) - Ns);
  int g;
  u64 s2;  // death of the tip: retreat to the nearest occupied site
  if (s == 0) {
    g = M + 1;
    s2 = FULL;
  } else {
    g = __builtin_ctzll(s) + 1;
    s2 = (s >> g) | (FULL ^ (FULL >> g));
  }
  tot += (i128)c.den * (-(i128)g * c.D + numerator(c, s2) - Ns);
  for (int i = 1; i <= M; ++i) {
    const u64 b = 1ull << (i - 1);
    if (s & b) {
      tot += (i128)c.den * (numerator(c, s ^ b) - Ns);
    } else {
      const int left = (i == 1) ? 1 : (int)((s >> (i - 2)) & 1);
      const int right = (i == M) ? 1 : (int)((s >> i) & 1);
      if (left + right) tot += (i128)c.lam * (left + right) * (numerator(c, s | b) - Ns);
    }
  }
  return tot;
}

struct Best {
  i128 v = 0;
  u64 s = 0;
  bool has = false;
};
inline void update(Best& b, i128 v, u64 s) {
  if (!b.has || v > b.v || (v == b.v && s < b.s)) {
    b.v = v;
    b.s = s;
    b.has = true;
  }
}

struct Item {
  int g, c;
  u64 t, w0, nw;
};

inline u64 item_key(int g, int c, u64 t, u64 w0) {
  return ((u64)(2 * g + c) << 48) ^ (t << 24) ^ (w0 / CB);
}

inline void flush_bits(u64* bm, u64 word, u64 mask, u64& dup) {
  const u64 old = __atomic_fetch_or(&bm[word], mask, __ATOMIC_RELAXED);
  dup += (u64)__builtin_popcountll(old & mask);
}

struct alignas(64) ThreadState {
  Best best;
  u64 dup = 0;
  std::vector<u64> count;  // index g (1..m) for tiled groups, 0 for the x == 0 row
};

inline void split128(i128 v, i64* hi, u64* lo) {
  *hi = (i64)(v >> 64);
  *lo = (u64)v;
}

}  // namespace

extern "C" {

int engine_simd_lanes() { return VL; }
int engine_mr() { return MR; }
int engine_nr() { return NR; }

int engine_direct(int m, int n, int r, i64 lam, i64 den, i64 D, const i64* U, const i64* V,
                  const i64* f, i64 count, const u64* states, i64* out_hi, u64* out_lo) {
  if (m < 1 || n < 1 || m + n > 40 || r < 1) return -1;
  Ctx c{};
  c.m = m; c.n = n; c.r = r; c.M = m + n;
  c.lam = lam; c.den = den; c.D = D;
  c.X = 1ull << m; c.Y = 1ull << n; c.FULL = (1ull << c.M) - 1;
  c.U = U; c.V = V; c.f = f;
  for (i64 i = 0; i < count; ++i) {
    if (states[i] > c.FULL) return -2;
    split128(direct_value(c, states[i]), &out_hi[i], &out_lo[i]);
  }
  return 0;
}

// out[0..1] max (hi, lo), out[2] argmax, out[3] states covered, out[4] bitmap bits set,
// out[5] duplicate visits, out[6] microseconds, out[7] work items, out[8] threads.
// gcount[g] = states covered with retreat g (1..m) and gcount[0] = states with x == 0.
int engine_run(int m, int n, int r, i64 lam, i64 den, i64 D, int nP, int nQ, int beta, int gamma,
               const double* PT, const double* QT, const i64* U, const i64* V, const i64* f,
               const i64* Arow, int gmin, int use_bitmap, int nthreads, i64 nsamples,
               const u64* samples, i64* samp_hi, u64* samp_lo, i64* samp_found, i64* out,
               i64* gcount) {
  if (m < 1 || n < m || m > 20 || n > 24 || r < 1 || r > 4096) return -1;
  if (nP < 1 || nQ < 1 || nP > 8 || nQ > 8 || beta < 1 || gamma < 1 || beta > 52 || gamma > 52)
    return -1;
  // verify.py proves sum_pq S_pq 2^(beta p + gamma q) + max|row scalar| < 2^125 before the
  // call, which bounds every __int128 partial sum below; this is only a coarse sanity check.
  if ((i64)beta * (nP - 1) + (i64)gamma * (nQ - 1) > 124) return -2;
  const auto t_start = std::chrono::steady_clock::now();

  Ctx c{};
  c.m = m; c.n = n; c.r = r; c.M = m + n; c.K = 4 * r;
  c.nP = nP; c.nQ = nQ; c.beta = beta; c.gamma = gamma;
  c.lam = lam; c.den = den; c.D = D;
  c.X = 1ull << m; c.Y = 1ull << n; c.FULL = (1ull << c.M) - 1;
  c.PT = PT; c.QT = QT; c.U = U; c.V = V; c.f = f; c.Arow = Arow;
  const int K = c.K;

  // Work items: retreat g (x has its lowest set bit at g-1), crossing bit c = top bit of x,
  // tail t = low g bits of y, and a block of columns w = y >> g.
  std::vector<Item> items;
  for (int g = std::max(gmin, 1); g <= m; ++g)
    for (int cc = 0; cc < 2; ++cc) {
      if (g == m && cc == 0) continue;  // x = 2^(m-1) is the only state with g = m
      const u64 W = 1ull << (n - g);
      for (u64 t = 0; t < (1ull << g); ++t)
        for (u64 w0 = 0; w0 < W; w0 += CB) items.push_back({g, cc, t, w0, std::min<u64>(CB, W - w0)});
    }

  // Requested sample states, routed to the work item that evaluates them.
  std::unordered_map<u64, std::vector<i64>> smap;
  std::vector<i64> row0;
  for (i64 i = 0; i < nsamples; ++i) {
    samp_found[i] = 0;
    const u64 s = samples[i];
    if (s > c.FULL) continue;
    const u64 x = s & (c.X - 1), y = s >> m;
    if (x == 0) {
      row0.push_back(i);
      continue;
    }
    const int g = __builtin_ctzll(x) + 1;
    if (g < gmin) continue;
    const int cc = (int)(x >> (m - 1));
    const u64 t = y & ((1ull << g) - 1), w = y >> g;
    smap[item_key(g, cc, t, (w / CB) * CB)].push_back(i);
  }

  const u64 nwords = (c.FULL >> 6) + 1;
  u64* bm = nullptr;
  if (use_bitmap) {
    bm = (u64*)std::calloc(nwords, sizeof(u64));
    if (!bm) return -3;
  }

  const int nth = nthreads > 0 ? nthreads : omp_get_max_threads();
  std::vector<ThreadState> ts(nth);
  for (auto& t : ts) t.count.assign(m + 1, 0);

#pragma omp parallel num_threads(nth)
  {
    ThreadState& T = ts[omp_get_thread_num()];
    std::vector<double> Qp((size_t)CB * nQ * K), Pp((size_t)nP * K * MR), Cbuf(MR * NR);
    std::vector<i128> acc(MR * NR);
    u64 xi[MR], ys[NR];
    bool rv[MR], cv[NR];
    i128 rs[MR];

#pragma omp for schedule(dynamic, 1)
    for (size_t it = 0; it < items.size(); ++it) {
      const Item I = items[it];
      const int g = I.g, cc = I.c;
      const u64 t = I.t;
      const int t0 = (int)(t & 1);
      const auto sm = smap.find(item_key(g, cc, t, I.w0));
      const std::vector<i64>* slist = sm == smap.end() ? nullptr : &sm->second;

      // Column operands: V[y], B_c[y], V[y1], V[yD] (y1: shift right, yD: retreat by g).
      const int nstrips = (int)((I.nw + NR - 1) / NR);
      for (int st = 0; st < nstrips; ++st)
        for (int jj = 0; jj < NR; ++jj) {
          const u64 w = I.w0 + (u64)st * NR + jj;
          const bool ok = w < I.w0 + I.nw;
          const u64 y = t | (w << g);
          const u64 y1 = ((y << 1) | (u64)cc) & (c.Y - 1);
          const u64 yD = (y >> g) | (c.Y - (c.Y >> g));
          for (int q = 0; q < nQ; ++q) {
            double* dst = Qp.data() + ((size_t)(st * nQ + q) * K) * NR + jj;
            if (!ok) {
              for (int k = 0; k < K; ++k) dst[(size_t)k * NR] = 0.0;
              continue;
            }
            const double* s0 = qtab(c, 0, q, y);
            const double* s1 = qtab(c, 1 + cc, q, y);
            const double* s2 = qtab(c, 0, q, y1);
            const double* s3 = qtab(c, 0, q, yD);
            for (int k = 0; k < r; ++k) {
              dst[(size_t)k * NR] = s0[k];
              dst[(size_t)(r + k) * NR] = s1[k];
              dst[(size_t)(2 * r + k) * NR] = s2[k];
              dst[(size_t)(3 * r + k) * NR] = s3[k];
            }
          }
        }

      const u64 hcount = (g < m) ? (1ull << (m - g - 1)) : 1;
      const u64 hlo = (g < m) ? (u64)cc * hcount : 0;
      for (u64 h0 = 0; h0 < hcount; h0 += MR) {
        // Row operands: A'_{t0}[x], U[x], lam*U[x1], den*U[xD] and the row scalar.
        u64 x1v[MR], xDv[MR];
        for (int i = 0; i < MR; ++i) {
          rv[i] = h0 + i < hcount;
          xi[i] = rv[i] ? ((1ull << (g - 1)) | ((hlo + h0 + i) << g)) : 0;
          x1v[i] = ((xi[i] << 1) | 1) & (c.X - 1);
          xDv[i] = (xi[i] >> g) | (t << (m - g));
          rs[i] = rv[i] ? (i128)Arow[(size_t)t0 * c.X + xi[i]] + (i128)den * f[xDv[i]] -
                              (i128)den * g * D
                        : 0;
        }
        for (int p = 0; p < nP; ++p)
          for (int i = 0; i < MR; ++i) {
            double* dst = Pp.data() + (size_t)p * K * MR + i;
            if (!rv[i]) {
              for (int k = 0; k < K; ++k) dst[(size_t)k * MR] = 0.0;
              continue;
            }
            const double* s0 = ptab(c, t0, p, xi[i]);
            const double* s1 = ptab(c, 2, p, xi[i]);
            const double* s2 = ptab(c, 3, p, x1v[i]);
            const double* s3 = ptab(c, 4, p, xDv[i]);
            for (int k = 0; k < r; ++k) {
              dst[(size_t)k * MR] = s0[k];
              dst[(size_t)(r + k) * MR] = s1[k];
              dst[(size_t)(2 * r + k) * MR] = s2[k];
              dst[(size_t)(3 * r + k) * MR] = s3[k];
            }
          }

        for (int st = 0; st < nstrips; ++st) {
          for (int jj = 0; jj < NR; ++jj) {
            const u64 w = I.w0 + (u64)st * NR + jj;
            cv[jj] = w < I.w0 + I.nw;
            ys[jj] = t | (w << g);
          }
          std::fill(acc.begin(), acc.end(), (i128)0);
          for (int p = 0; p < nP; ++p)
            for (int q = 0; q < nQ; ++q) {
              micro_kernel(K, Pp.data() + (size_t)p * K * MR,
                           Qp.data() + (size_t)(st * nQ + q) * K * NR, Cbuf.data());
              // Exact: |Cbuf| < 2^52 is an integer; the scale 2^(beta p + gamma q) is a power
              // of two, and verify.py bounds the running sum below 2^125.
              const i128 scale = (i128)1 << (beta * p + gamma * q);
              for (int e = 0; e < MR * NR; ++e) acc[e] += (i128)(i64)Cbuf[e] * scale;
            }
          u64 nvr = 0, nvc = 0;
          for (int i = 0; i < MR; ++i) nvr += rv[i];
          for (int jj = 0; jj < NR; ++jj) nvc += cv[jj];
          for (int i = 0; i < MR; ++i) {
            if (!rv[i]) continue;
            for (int jj = 0; jj < NR; ++jj) {
              if (!cv[jj]) continue;
              update(T.best, acc[i * NR + jj] + rs[i], xi[i] | (ys[jj] << m));
            }
          }
          T.count[g] += nvr * nvc;
          if (bm) {
            for (int jj = 0; jj < NR; ++jj) {
              if (!cv[jj]) continue;
              u64 word = ~0ull, mask = 0;
              for (int i = 0; i < MR; ++i) {
                if (!rv[i]) continue;
                const u64 s = xi[i] | (ys[jj] << m);
                if ((s >> 6) != word) {
                  if (mask) flush_bits(bm, word, mask, T.dup);
                  word = s >> 6;
                  mask = 0;
                }
                mask |= 1ull << (s & 63);
              }
              if (mask) flush_bits(bm, word, mask, T.dup);
            }
          }
          if (slist) {
            for (const i64 sid : *slist) {
              const u64 s = samples[sid];
              const u64 x = s & (c.X - 1), y = s >> m;
              const u64 h = (x >> g) - hlo;
              const u64 w = y >> g;
              const u64 wst = I.w0 + (u64)st * NR;
              if (h < h0 || h >= h0 + MR || w < wst || w >= wst + NR) continue;
              const int i = (int)(h - h0), jj = (int)(w - wst);
              if (!rv[i] || !cv[jj] || xi[i] != x || ys[jj] != y) continue;
              split128(acc[i * NR + jj] + rs[i], &samp_hi[sid], &samp_lo[sid]);
              samp_found[sid] += 1;
            }
          }
        }
      }
    }

    // Row x == 0: retreat beyond the x block (or the empty window); evaluate directly.
#pragma omp for schedule(dynamic, 256)
    for (i64 yy = 0; yy < (i64)c.Y; ++yy) {
      const u64 s = (u64)yy << m;
      update(T.best, direct_value(c, s), s);
      T.count[0] += 1;
      if (bm) flush_bits(bm, s >> 6, 1ull << (s & 63), T.dup);
    }
  }

  for (const i64 sid : row0) {
    split128(direct_value(c, samples[sid]), &samp_hi[sid], &samp_lo[sid]);
    samp_found[sid] += 1;
  }

  Best best;
  u64 dup = 0, total = 0;
  for (int g = 0; g <= m; ++g) gcount[g] = 0;
  for (const auto& t : ts) {
    if (t.best.has) update(best, t.best.v, t.best.s);
    dup += t.dup;
    for (int g = 0; g <= m; ++g) {
      gcount[g] += (i64)t.count[g];
      total += t.count[g];
    }
  }
  u64 bits = 0;
  if (bm) {
#pragma omp parallel for reduction(+ : bits) num_threads(nth)
    for (i64 wi = 0; wi < (i64)nwords; ++wi) bits += (u64)__builtin_popcountll(bm[wi]);
    std::free(bm);
  }
  split128(best.v, &out[0], (u64*)&out[1]);
  out[2] = (i64)best.s;
  out[3] = (i64)total;
  out[4] = (i64)bits;
  out[5] = (i64)dup;
  out[6] = (i64)std::chrono::duration_cast<std::chrono::microseconds>(
               std::chrono::steady_clock::now() - t_start)
               .count();
  out[7] = (i64)items.size();
  out[8] = nth;
  return best.has ? 0 : -4;
}

}  // extern "C"
