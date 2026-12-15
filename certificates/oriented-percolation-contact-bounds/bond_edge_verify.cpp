// bond_edge_verify.cpp
//
// Rigorous integer upper-operator iteration for the right edge of oriented bond
// percolation on the parity lattice, seen through a window of width L behind the
// tip, with every site at offset >= L behind the tip filled (a dominating chain).
//
//   state s       : L-1 bits, bit i = occupancy at offset i+1 behind the tip
//   a[-1] = 0, a[0] = 1 (tip), a[k] = bit k-1 of s (1 <= k <= L-1), a[k] = 1 (k >= L)
//   child j       : wet with prob q(a[j-1] + a[j]),  q(0)=0, q(1)=p, q(2)=2p-p^2
//   J             : first wet child; edge move 1 - 2J; new state bit k-1 = child J+k
//   (T H)(s)      = S * E_s[1 - 2J] + E_s[H(s')]
//
// One step computes an integer array H_{K+1} with H_{K+1}(s) >= (T H_K)(s) for
// every state (exact rational inequality), overwriting H_K in place, and reports
// max_s (H_{K+1}(s) - H_K(s)).  A negative maximum verifies the drift bound with
// potential H_K.  README.md gives the proof of every inequality used here.
//
// Memory for L = 32: H 8 GiB (int32), G 16 GiB (int32), suffix memo 2 GiB (int64).

#include <algorithm>
#include <chrono>
#include <cerrno>
#include <cinttypes>
#include <climits>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#include <omp.h>
#include <sys/mman.h>

using i32 = int32_t;
using i64 = int64_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i128 = __int128;

// Mutation switch used only by the self-test to prove the oracle comparison has teeth.
//   1: floor instead of ceil in the G transform     2: floor instead of ceil in R
//   3: child 0 treated as having two wet parents     4: tail beyond the window empty
//   5: geometric terminal uses p instead of 2p-p^2
#ifndef MUT
#define MUT 0
#endif

[[noreturn]] static void die(const char* fmt, ...) {
  fflush(stdout);
  va_list ap;
  va_start(ap, fmt);
  fprintf(stderr, "ERROR: ");
  vfprintf(stderr, fmt, ap);
  fprintf(stderr, "\n");
  va_end(ap);
  exit(1);
}

static double now_s() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

static constexpr double kGiB = 1024.0 * 1024.0 * 1024.0;

// ---------------------------------------------------------------------------
// Model constants. Every child probability is an exact integer over 2^K.

struct Model {
  int L = 32;       // tip + (L-1) state bits
  int B = 31;       // number of state bits
  i64 P = 5247;     // p = P / 2^k
  int k = 13;
  int K = 26;       // q(c) = Q[c] / 2^K exactly
  i64 Q[3] = {0, 0, 0};
  i64 A = 0;        // (1 - r) * 2^K where r = 2p - p^2
  i64 S = 1000000;  // drift units per lattice step
  u64 maskL = 0;    // L low bits
};

static Model make_model(int L, i64 P, int k, i64 S) {
  if (L < 2 || L > 32) die("--L must be in [2, 32]");
  if (k < 1 || k > 15) die("--pbits must be in [1, 15]");
  if (P <= 0 || P >= (i64(1) << k)) die("need 0 < pnum < 2^pbits");
  if (S <= 0 || S > (i64(1) << 31)) die("--S must be in [1, 2^31]");
  Model M;
  M.L = L;
  M.B = L - 1;
  M.P = P;
  M.k = k;
  M.K = 2 * k;
  M.S = S;
  const i64 one = i64(1) << M.K;
  const i64 qbar = (i64(1) << k) - P;  // (1-p) 2^k
  M.A = qbar * qbar;                   // (1-p)^2 2^K = (1-r) 2^K
  M.Q[0] = 0;
  M.Q[1] = P << k;                     // p 2^K
  M.Q[2] = one - M.A;                  // (2p-p^2) 2^K
  M.maskL = (u64(1) << L) - 1;
  return M;
}

// ceil(Qn * d / 2^K) with a 128-bit product.
static inline i64 ceil_mul(i64 Qn, i64 d, int K) {
  const i128 x = (i128)Qn * (i128)d;
#if MUT == 2
  return (i64)(x >> K);
#else
  return (i64)(-((-x) >> K));
#endif
}

// a + ceil(Qn * (b - a) / 2^K) for the G sweeps. Preconditions (guarded by the
// caller's range choice): |a|, |b| <= 2^30 - 1, 0 <= Qn <= 2^K, K <= 30. Then
// b - a fits int32, |Qn (b - a)| < 2^61, and the biased value below lies in
// (0, 2^63), so the unsigned shift is an exact floor. The result lies between
// a and b, so it fits int32 and keeps the precondition for later sweeps.
static constexpr i64 kBias = i64(1) << 62;
static inline i32 comb32(i32 a, i32 b, i64 Qn, int K) {
  const i64 prod = Qn * (i64)(i32)(b - a);
#if MUT == 1
  const u64 t = (u64)(prod + kBias);
#else
  const u64 t = (u64)(prod + kBias + ((i64(1) << K) - 1));
#endif
  return (i32)((i64)a + ((i64)(t >> K) - (kBias >> K)));
}

// ---------------------------------------------------------------------------
// Large allocations.

template <class T>
static T* big_alloc(u64 n, const char* what) {
  const size_t bytes = (size_t)(n * sizeof(T));
  void* p = mmap(nullptr, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) die("cannot allocate %.3f GiB for %s", bytes / kGiB, what);
#ifdef MADV_HUGEPAGE
  madvise(p, bytes, MADV_HUGEPAGE);
#endif
  return (T*)p;
}

template <class T>
static void big_free(T* p, u64 n) {
  if (p) munmap((void*)p, (size_t)(n * sizeof(T)));
}

// ---------------------------------------------------------------------------
// Raw little-endian int32 files.

static u64 file_size(FILE* fp, const std::string& path) {
  if (fseeko(fp, 0, SEEK_END) != 0) die("cannot seek %s", path.c_str());
  const off_t sz = ftello(fp);
  if (sz < 0) die("cannot tell size of %s", path.c_str());
  if (fseeko(fp, 0, SEEK_SET) != 0) die("cannot seek %s", path.c_str());
  return (u64)sz;
}

static void read_raw(const std::string& path, void* dst, u64 bytes) {
  FILE* fp = fopen(path.c_str(), "rb");
  if (!fp) die("cannot open %s", path.c_str());
  const u64 sz = file_size(fp, path);
  if (sz != bytes)
    die("%s has %" PRIu64 " bytes, expected %" PRIu64, path.c_str(), sz, bytes);
  char* d = (char*)dst;
  u64 done = 0;
  while (done < bytes) {
    const size_t chunk = (size_t)std::min<u64>(bytes - done, u64(1) << 28);
    if (fread(d + done, 1, chunk, fp) != chunk) die("short read on %s", path.c_str());
    done += chunk;
  }
  fclose(fp);
}

static void write_raw(const std::string& path, const void* src, u64 bytes) {
  FILE* fp = fopen(path.c_str(), "wb");
  if (!fp) die("cannot create %s", path.c_str());
  const char* s = (const char*)src;
  u64 done = 0;
  while (done < bytes) {
    const size_t chunk = (size_t)std::min<u64>(bytes - done, u64(1) << 28);
    if (fwrite(s + done, 1, chunk, fp) != chunk) die("short write on %s", path.c_str());
    done += chunk;
  }
  if (fclose(fp) != 0) die("cannot close %s", path.c_str());
}

// ---------------------------------------------------------------------------
// Guarded expander: H[x + 2^xbits y] = floor(dot(U[x], V[y]) / div), exact.

static inline i64 floordiv64(i64 a, i64 d) {
  i64 q = a / d;
  if ((a % d) != 0 && a < 0) --q;
  return q;
}
static inline i128 floordiv128(i128 a, i64 d) {
  i128 q = a / d;
  if ((a % d) != 0 && a < 0) --q;
  return q;
}

static void expand_H(const Model& M, const std::string& upath, const std::string& vpath,
                     int xbits, int rank, i64 div, i32* H) {
  if (xbits < 0 || xbits > M.B) die("--xbits must be in [0, L-1]");
  if (rank < 1 || rank > 4096) die("--rank must be in [1, 4096]");
  if (div <= 0) die("--div must be positive");
  const int ybits = M.B - xbits;
  const u64 nx = u64(1) << xbits, ny = u64(1) << ybits;
  std::vector<i32> U(nx * rank), V(ny * rank);
  read_raw(upath, U.data(), U.size() * 4);
  read_raw(vpath, V.data(), V.size() * 4);
  std::vector<i32> UT(nx * rank);
  std::vector<i64> mu(rank, 0), mv(rank, 0);
  for (u64 x = 0; x < nx; ++x)
    for (int c = 0; c < rank; ++c) {
      const i32 u = U[x * rank + c];
      UT[(u64)c * nx + x] = u;
      mu[c] = std::max(mu[c], u < 0 ? -(i64)u : (i64)u);
    }
  for (u64 y = 0; y < ny; ++y)
    for (int c = 0; c < rank; ++c) {
      const i32 v = V[y * rank + c];
      mv[c] = std::max(mv[c], v < 0 ? -(i64)v : (i64)v);
    }
  i128 bound = 0;
  for (int c = 0; c < rank; ++c) bound += (i128)mu[c] * (i128)mv[c];
  // Every partial sum of the dot product is bounded in absolute value by `bound`.
  const bool fast = bound <= (i128)INT64_MAX;
  printf("expand: U %" PRIu64 "x%d  V %" PRIu64 "x%d  div=%" PRId64 "  sum_k max|U_k| max|V_k| %s 2^63-1 -> %s accumulation\n",
         nx, rank, ny, rank, div, fast ? "<=" : ">", fast ? "int64" : "int128");
  i64 bad = 0;
  const double t0 = now_s();
#pragma omp parallel reduction(+ : bad)
  {
    std::vector<i64> acc(fast ? nx : 0);
    std::vector<i128> acc2(fast ? 0 : nx);
#pragma omp for schedule(static)
    for (u64 y = 0; y < ny; ++y) {
      const i32* vy = &V[y * rank];
      i32* out = H + y * nx;
      if (fast) {
        std::fill(acc.begin(), acc.end(), 0);
        for (int c = 0; c < rank; ++c) {
          const i32 v = vy[c];
          if (v == 0) continue;
          const i32* u = &UT[(u64)c * nx];
          i64* ac = acc.data();
          for (u64 x = 0; x < nx; ++x) ac[x] += (i64)u[x] * (i64)v;
        }
        for (u64 x = 0; x < nx; ++x) {
          const i64 h = floordiv64(acc[x], div);
          if (h < INT32_MIN || h > INT32_MAX) {
            ++bad;
            out[x] = 0;
          } else {
            out[x] = (i32)h;
          }
        }
      } else {
        std::fill(acc2.begin(), acc2.end(), (i128)0);
        for (int c = 0; c < rank; ++c) {
          const i128 v = vy[c];
          const i32* u = &UT[(u64)c * nx];
          for (u64 x = 0; x < nx; ++x) acc2[x] += (i128)u[x] * v;
        }
        for (u64 x = 0; x < nx; ++x) {
          const i128 h = floordiv128(acc2[x], div);
          if (h < INT32_MIN || h > INT32_MAX) {
            ++bad;
            out[x] = 0;
          } else {
            out[x] = (i32)h;
          }
        }
      }
    }
  }
  if (bad) die("%" PRId64 " expanded potential values do not fit int32", bad);
  printf("expand: done in %.1f s\n", now_s() - t0);
}

static void check_hsample(const std::string& path, const Model& M, const i32* H) {
  FILE* fp = fopen(path.c_str(), "r");
  if (!fp) die("cannot open %s", path.c_str());
  long long s, h;
  u64 n = 0, bad = 0;
  int rc;
  while ((rc = fscanf(fp, "%lld %lld", &s, &h)) == 2) {
    if (s < 0 || (u64)s >= (u64(1) << M.B)) die("hsample state %lld out of range", s);
    ++n;
    if ((i64)H[s] != (i64)h) {
      if (bad < 10) fprintf(stderr, "hsample mismatch at s=%lld: expander %d, sample %lld\n", s, H[s], h);
      ++bad;
    }
  }
  if (rc != EOF) die("malformed line in %s", path.c_str());
  fclose(fp);
  if (n == 0) die("%s has no samples", path.c_str());
  if (bad) die("expander disagrees with %" PRIu64 " of %" PRIu64 " independent samples", bad, n);
  printf("hsample: %" PRIu64 " independent exact samples agree with the expander\n", n);
}

// ---------------------------------------------------------------------------
// Post-success continuation transform.
//
// G[b] for b in {0,1}^L (bit i = a[J+i]) is E[H(s')] where new bit i-1 is wet with
// probability q(b_{i-1} + b_i), i = 1..L-1, independently. G is computed in place
// from F_0[b_0 + 2 s'] = H(s') by L-1 sweeps; sweep m replaces coordinate m+1 (the
// new bit s'_{m+1}) by b_{m+1} with control bit b_m. Sweeps are tiled so that a
// run of consecutive sweeps happens on a cache-resident tile.

struct Pass {
  int m_lo, m_hi, g;  // sweeps m in [m_lo, m_hi); tile = bits [0,g) and [m_lo, m_hi]
};

static std::vector<Pass> plan_passes(int L, int tile_log2, int glow) {
  std::vector<Pass> plan;
  int m_lo = 0;
  while (m_lo < L - 1) {
    int g = (m_lo == 0) ? 0 : std::min(std::min(glow, m_lo), std::max(0, tile_log2 - 2));
    int w = std::max(2, tile_log2 - g);
    int m_hi = std::min(L - 1, m_lo + w - 1);
    plan.push_back({m_lo, m_hi, g});
    m_lo = m_hi;
  }
  return plan;
}

static void local_sweep(i32* t, u64 n, int cb, const Model& M) {
  const int K = M.K;
  const i64 q1 = M.Q[1], q2 = M.Q[2];
  const u64 cs = u64(1) << cb, ts = cs << 1;
  for (u64 up = 0; up < n; up += 2 * ts) {
    {  // control 0: target 0 has q(0) = 0 (unchanged), target 1 has q(1)
      const i32* p0 = t + up;
      i32* p1 = t + up + ts;
      for (u64 l = 0; l < cs; ++l) p1[l] = comb32(p0[l], p1[l], q1, K);
    }
    {  // control 1: target 0 has q(1), target 1 has q(2)
      i32* p0 = t + up + cs;
      i32* p1 = t + up + cs + ts;
      for (u64 l = 0; l < cs; ++l) {
        const i32 a = p0[l], b = p1[l];
        p0[l] = comb32(a, b, q1, K);
        p1[l] = comb32(a, b, q2, K);
      }
    }
  }
}

static void run_pass(const Model& M, i32* G, const Pass& ps, const i32* H, i64 c0, i64 scale) {
  const int L = M.L, g = ps.g, w = ps.m_hi - ps.m_lo + 1;
  const int lowOuter = ps.m_lo - g, highOuter = L - 1 - ps.m_hi;
  const u64 nOuter = u64(1) << (lowOuter + highOuter);
  const u64 tileN = u64(1) << (g + w);
  const bool contiguous = (g == ps.m_lo);
  if (H && !contiguous) die("internal: fill pass must be contiguous");
#pragma omp parallel
  {
    std::vector<i32> buf(contiguous ? 0 : tileN);
#pragma omp for schedule(static)
    for (u64 o = 0; o < nOuter; ++o) {
      const u64 ol = o & ((u64(1) << lowOuter) - 1);
      const u64 oh = o >> lowOuter;
      const u64 base = (ol << g) | (oh << (ps.m_hi + 1));
      i32* t;
      if (contiguous) {
        t = G + base;
        if (H)
          for (u64 i = 0; i < tileN; ++i) t[i] = (i32)(((i64)H[(base + i) >> 1] - c0) * scale);
      } else {
        t = buf.data();
        for (u64 mid = 0; mid < (u64(1) << w); ++mid)
          memcpy(t + (mid << g), G + base + (mid << ps.m_lo), sizeof(i32) << g);
      }
      for (int m = ps.m_lo; m < ps.m_hi; ++m) local_sweep(t, tileN, g + (m - ps.m_lo), M);
      if (!contiguous)
        for (u64 mid = 0; mid < (u64(1) << w); ++mid)
          memcpy(G + base + (mid << ps.m_lo), t + (mid << g), sizeof(i32) << g);
    }
  }
}

// ---------------------------------------------------------------------------
// Suffix recurrence.
//
// For a word w = (w_0, w_1, ..., w_{n-1}) followed by infinitely many 1s, where
// (w_0, w_1) are the parents of the current child,
//   R(w) = E[ S (1 - 2 (J - j)) + G(b_J) | children before j failed ]
//        = q(w_0+w_1) [S + G(w_1..)] + (1 - q(w_0+w_1)) [R(w_1..) - 2S],
//   R(1^inf) = S + G(1^L) - 2 S (1-r)/r.
// Index of w: w_0 is bit 0. Values are computed upward-rounded.

static inline i64 r_step(const Model& M, i64 S2, int c, i64 gval, i64 Rtail) {
  const i64 X = S2 + gval;
  const i64 Y = Rtail - 2 * S2;
  return Y + ceil_mul(M.Q[c], X - Y, M.K);
}

static i64 r_terminal(const Model& M, const i32* G, i64 S2) {
  // ceil(S2 + G1 - 2 S2 (1-r)/r) = S2 + G1 - floor(2 S2 A / (2^K - A)).
  i64 A = M.A;
#if MUT == 5
  A = ((i64(1) << M.k) - M.P) << M.k;  // (1-p) 2^K
#endif
  const i128 num = (i128)2 * S2 * A;
  const i128 den = ((i128)1 << M.K) - A;
  return S2 + (i64)G[M.maskL] - (i64)(num / den);
}

static inline u64 pad_ones(const Model& M, u64 bits, int nbits) {
#if MUT == 4
  (void)M;
  (void)nbits;
  return bits;
#else
  return (bits | (~u64(0) << nbits)) & M.maskL;
#endif
}

// memo[i] = R(word of length n0 with index i), built in place for n = 1..n0.
static void build_memo(const Model& M, const i32* G, i64 S2, int n0, i64* memo) {
  memo[0] = r_terminal(M, G, S2);
  for (int n = 1; n <= n0; ++n) {
    auto entry = [&](u64 i, i64 Rtail) -> i64 {
      const u64 gidx = pad_ones(M, i >> 1, n - 1);
      const int c = (int)(i & 1) + (int)(gidx & 1);
      return r_step(M, S2, c, (i64)G[gidx], Rtail);
    };
    // Block [2^{t-1}, 2^t) reads R_{n-1} on [2^{t-2}, 2^{t-1}) and is done before
    // that range is overwritten; index 0 last.
    for (int t = n; t >= 1; --t) {
      const u64 lo = u64(1) << (t - 1), hi = u64(1) << t;
#pragma omp parallel for schedule(static) if (hi - lo >= 65536)
      for (u64 i = lo; i < hi; ++i) memo[i] = entry(i, memo[i >> 1]);
    }
    memo[0] = entry(0, memo[0]);
  }
}

// ---------------------------------------------------------------------------
// Main scan: H_{K+1}(s) = ceil(T^ H_K (s)) for every state, in place.

struct ScanStats {
  i64 maxdiff = INT64_MIN;
  u64 argmax = 0;
  i64 mindiff = INT64_MAX;
  i64 maxfine = INT64_MIN;
  u64 argfine = 0;
  u64 nonneg = 0;
  i64 hmin = INT64_MAX, hmax = INT64_MIN;
  u64 hash = 0;
  u64 overflow = 0;
};

static inline u64 mix64(u64 z) {
  z += 0x9e3779b97f4a7c15ull;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}

static ScanStats scan_states(const Model& M, const i32* G, const i64* memo, int n0, i64 S2, int f,
                             i64 c0, i32* H, i64* fine_out) {
  const int L = M.L;
  const u64 N = u64(1) << M.B;
  const int jstar = L + 1 - n0;  // first index handled by the memo (>= 2)
  const int mshift = jstar - 2;
  const i64 scale = i64(1) << f;
  ScanStats tot;
#pragma omp parallel
  {
    ScanStats st;
    const int nt = omp_get_num_threads(), id = omp_get_thread_num();
    const u64 lo = N / nt * id + std::min<u64>(id, N % nt);
    const u64 hi = lo + N / nt + (id < (int)(N % nt) ? 1 : 0);
    for (u64 s = lo; s < hi; ++s) {
      i64 R = memo[s >> mshift];
      for (int j = jstar - 1; j >= 0; --j) {
        int ajm1, aj;
        u64 gidx;
        if (j == 0) {
#if MUT == 3
          ajm1 = 1;
#else
          ajm1 = 0;
#endif
          aj = 1;
          gidx = 1 + 2 * s;
        } else {
          ajm1 = (j == 1) ? 1 : (int)((s >> (j - 2)) & 1);
          aj = (j <= L - 1) ? (int)((s >> (j - 1)) & 1) : 1;
          gidx = pad_ones(M, s >> (j - 1), L - j);
        }
        R = r_step(M, S2, ajm1 + aj, (i64)G[gidx], R);
      }
      // R is the scaled, centred upper bound of (T H)(s).
      const i64 hnew = -((-R) >> f) + c0;
      const i64 hold = H[s];
      if (hnew < INT32_MIN || hnew > INT32_MAX) {
        ++st.overflow;
        continue;
      }
      const i64 diff = hnew - hold;
      const i64 fine = R - (hold - c0) * scale;
      if (diff > st.maxdiff) { st.maxdiff = diff; st.argmax = s; }
      if (diff < st.mindiff) st.mindiff = diff;
      if (fine > st.maxfine) { st.maxfine = fine; st.argfine = s; }
      if (diff >= 0) ++st.nonneg;
      st.hmin = std::min(st.hmin, hnew);
      st.hmax = std::max(st.hmax, hnew);
      st.hash += mix64((s << 32) ^ (u64)(u32)(i32)hnew);
      if (fine_out) fine_out[s] = R + c0 * scale;
      H[s] = (i32)hnew;
    }
#pragma omp critical
    {
      // Deterministic merge: ties go to the smallest state.
      if (st.maxdiff > tot.maxdiff || (st.maxdiff == tot.maxdiff && st.argmax < tot.argmax)) {
        tot.maxdiff = st.maxdiff;
        tot.argmax = st.argmax;
      }
      if (st.maxfine > tot.maxfine || (st.maxfine == tot.maxfine && st.argfine < tot.argfine)) {
        tot.maxfine = st.maxfine;
        tot.argfine = st.argfine;
      }
      tot.mindiff = std::min(tot.mindiff, st.mindiff);
      tot.nonneg += st.nonneg;
      tot.hmin = std::min(tot.hmin, st.hmin);
      tot.hmax = std::max(tot.hmax, st.hmax);
      tot.hash += st.hash;
      tot.overflow += st.overflow;
    }
  }
  return tot;
}

// ---------------------------------------------------------------------------

struct Args {
  int L = 32;
  i64 pnum = 5247;
  int pbits = 13;
  i64 S = 1000000;
  int steps = 1;
  int n0 = -1;
  int tile_log2 = 17;
  int glow = 8;
  int fmax = 12;
  int threads = 0;
  double mem_limit_gib = 29.0;
  bool dry_run = false;
  std::string u_path, v_path, h_in, h_out, fine_out, hsample;
  int xbits = 13;
  int rank = 48;
  i64 div = 10000;
};

static void usage() {
  printf(
      "usage: bond_edge_verify [options]\n"
      "  input (one of):\n"
      "    --u U.i32 --v V.i32   raw little-endian int32 factors, shapes (2^xbits, rank), (2^(L-1-xbits), rank)\n"
      "    --h-in H.i32          raw little-endian int32 potential, 2^(L-1) entries\n"
      "  model:   --L 32 --pnum 5247 --pbits 13 --S 1000000\n"
      "  factors: --xbits 13 --rank 48 --div 10000 [--hsample samples.txt]\n"
      "  run:     --steps 1 --threads 0 --mem-limit-gib 29 --dry-run\n"
      "  tuning:  --n0 L-4 (memo word length) --tile-log2 17 --glow 8 --fmax 12\n"
      "  output:  --h-out H.i32 (potential after the last step) --fine-out F.i64 (small L only)\n"
      "exit: 0 verified, 3 not verified within --steps, 1 error or guard failure\n");
}

static Args parse_args(int argc, char** argv) {
  Args a;
  for (int i = 1; i < argc; ++i) {
    const std::string k = argv[i];
    auto val = [&]() -> std::string {
      if (i + 1 >= argc) die("missing value for %s", k.c_str());
      return argv[++i];
    };
    auto ival = [&]() -> i64 {
      const std::string v = val();
      char* end = nullptr;
      errno = 0;
      const long long x = strtoll(v.c_str(), &end, 10);
      if (errno || !end || *end) die("bad integer for %s: %s", k.c_str(), v.c_str());
      return (i64)x;
    };
    if (k == "--L") a.L = (int)ival();
    else if (k == "--pnum") a.pnum = ival();
    else if (k == "--pbits") a.pbits = (int)ival();
    else if (k == "--S") a.S = ival();
    else if (k == "--steps") a.steps = (int)ival();
    else if (k == "--n0") a.n0 = (int)ival();
    else if (k == "--tile-log2") a.tile_log2 = (int)ival();
    else if (k == "--glow") a.glow = (int)ival();
    else if (k == "--fmax") a.fmax = (int)ival();
    else if (k == "--threads") a.threads = (int)ival();
    else if (k == "--mem-limit-gib") a.mem_limit_gib = atof(val().c_str());
    else if (k == "--dry-run") a.dry_run = true;
    else if (k == "--u") a.u_path = val();
    else if (k == "--v") a.v_path = val();
    else if (k == "--h-in") a.h_in = val();
    else if (k == "--h-out") a.h_out = val();
    else if (k == "--fine-out") a.fine_out = val();
    else if (k == "--hsample") a.hsample = val();
    else if (k == "--xbits") a.xbits = (int)ival();
    else if (k == "--rank") a.rank = (int)ival();
    else if (k == "--div") a.div = ival();
    else if (k == "--help" || k == "-h") { usage(); exit(0); }
    else die("unknown option %s (see --help)", k.c_str());
  }
  return a;
}

static void self_check_platform() {
  const u32 one = 1;
  unsigned char c;
  memcpy(&c, &one, 1);
  if (c != 1) die("raw files are little-endian; this host is not");
  volatile i64 m5 = -5;
  volatile i128 m5w = -5;
  if ((m5 >> 1) != -3 || (i64)(m5w >> 1) != -3) die("signed right shift is not arithmetic here");
}

int main(int argc, char** argv) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  self_check_platform();
  Args a = parse_args(argc, argv);
  if (a.threads > 0) omp_set_num_threads(a.threads);
  const Model M = make_model(a.L, a.pnum, a.pbits, a.S);
  const int n0 = (a.n0 < 0) ? std::max(0, M.L - 4) : a.n0;
  if (n0 > M.L - 1) die("--n0 must be in [0, L-1]");
  if (a.tile_log2 < 2 || a.tile_log2 > 24) die("--tile-log2 must be in [2, 24]");
  if (a.glow < 0 || a.glow > 20) die("--glow must be in [0, 20]");
  if (a.fmax < 0 || a.fmax > 20) die("--fmax must be in [0, 20]");
  if (a.steps < 0) die("--steps must be >= 0");
  const bool from_uv = !a.u_path.empty() || !a.v_path.empty();
  if (!a.dry_run) {
    if (from_uv == !a.h_in.empty()) die("give either --u/--v or --h-in");
    if (from_uv && (a.u_path.empty() || a.v_path.empty())) die("--u and --v go together");
  }
  if (!a.fine_out.empty() && M.L > 24) die("--fine-out is for small L only");

  const u64 NS = u64(1) << M.B, NG = u64(1) << M.L, NM = u64(1) << n0;
  const int nthreads = omp_get_max_threads();
  const std::vector<Pass> plan = plan_passes(M.L, a.tile_log2, a.glow);
  const double gib_H = NS * 4.0 / kGiB, gib_G = NG * 4.0 / kGiB, gib_M = NM * 8.0 / kGiB;
  const double gib_tiles = nthreads * (double)(u64(1) << a.tile_log2) * 4.0 / kGiB;
  const double gib_fine = a.fine_out.empty() ? 0.0 : NS * 8.0 / kGiB;
  double gib_uv = 0.0;
  if (from_uv) {
    const u64 nx = u64(1) << std::max(0, std::min(a.xbits, M.B));
    const u64 ny = u64(1) << (M.B - std::max(0, std::min(a.xbits, M.B)));
    gib_uv = (3.0 * nx + ny) * a.rank * 4.0 / kGiB;  // U, UT, V
  }
  const double peak = std::max(gib_H + gib_uv, gib_H + gib_G + gib_M + gib_tiles + gib_fine) + 0.05;

  printf("bond_edge_verify: L=%d states=2^%d p=%" PRId64 "/2^%d S=%" PRId64 " threads=%d\n", M.L, M.B, M.P, M.k,
         M.S, nthreads);
  printf("probabilities over 2^%d: q0=0 q1=%" PRId64 " q2=%" PRId64 " (1-r)=%" PRId64 "\n", M.K, M.Q[1], M.Q[2], M.A);
  printf("memory: H %.3f GiB, G %.3f GiB, memo %.3f GiB (word length %d), tiles %.3f GiB, peak est %.3f GiB, limit %.3f GiB\n",
         gib_H, gib_G, gib_M, n0, gib_tiles, peak, a.mem_limit_gib);
  printf("G passes:");
  for (const Pass& ps : plan) printf(" [sweeps %d..%d, low bits %d]", ps.m_lo, ps.m_hi - 1, ps.g);
  printf("\n");
  if (!(peak < a.mem_limit_gib)) die("estimated peak %.3f GiB is not below the limit %.3f GiB", peak, a.mem_limit_gib);
  if (a.dry_run) {
    printf("dry run: no allocation\n");
    return 0;
  }

  i32* H = big_alloc<i32>(NS, "H");
  if (from_uv) {
    expand_H(M, a.u_path, a.v_path, a.xbits, a.rank, a.div, H);
  } else {
    read_raw(a.h_in, H, NS * 4);
  }
  if (!a.hsample.empty()) check_hsample(a.hsample, M, H);

  i32* G = big_alloc<i32>(NG, "G");
  i64* memo = big_alloc<i64>(NM, "memo");
  i64* fine = a.fine_out.empty() ? nullptr : big_alloc<i64>(NS, "fine");

  int verified_step = -1;
  ScanStats last;
  for (int step = 0; step < a.steps; ++step) {
    const double t0 = now_s();
    i64 mn = INT64_MAX, mx = INT64_MIN;
#pragma omp parallel for reduction(min : mn) reduction(max : mx) schedule(static)
    for (u64 s = 0; s < NS; ++s) {
      mn = std::min<i64>(mn, H[s]);
      mx = std::max<i64>(mx, H[s]);
    }
    // Centre and scale so that |(H - c0) 2^f| <= 2^30 - 1 (precondition of comb32).
    const i64 c0 = mn + (mx - mn) / 2;
    const i64 half = std::max(mx - c0, c0 - mn);
    const i64 lim = (i64(1) << 30) - 1;
    if (half > lim) die("potential span %" PRId64 " is too wide for the int32 transform", mx - mn);
    int f = 0;
    auto rbound_ok = [&](int ff) {
      // |R| <= 2^30 + S2 (2L + 8 + 2 ceil(2^k / P)): drift magnitude bound with E[J - j] <= L + 1 + 1/p.
      const i128 S2 = (i128)M.S << ff;
      const i128 b = ((i128)1 << 30) + S2 * (2 * M.L + 8 + 2 * (((i64(1) << M.k) + M.P - 1) / M.P));
      return b < ((i128)1 << 60);
    };
    while (f < a.fmax && (half << (f + 1)) <= lim && rbound_ok(f + 1)) ++f;
    if (!rbound_ok(f)) die("S too large for 64-bit suffix values");
    const i64 S2 = M.S << f;

    double ta = now_s();
    run_pass(M, G, plan[0], H, c0, i64(1) << f);
    for (size_t i = 1; i < plan.size(); ++i) run_pass(M, G, plan[i], nullptr, 0, 0);
    const double tG = now_s() - ta;

    ta = now_s();
    build_memo(M, G, S2, n0, memo);
    const double tM = now_s() - ta;

    ta = now_s();
    const ScanStats st = scan_states(M, G, memo, n0, S2, f, c0, H, fine);
    const double tS = now_s() - ta;
    if (st.overflow) die("%" PRIu64 " updated potentials do not fit int32", st.overflow);
    last = st;

    printf("STEP k=%d c0=%" PRId64 " f=%d max_diff=%" PRId64 " argmax=%" PRIu64 " min_diff=%" PRId64
           " states_diff_ge0=%" PRIu64 " max_fine=%.6f argfine=%" PRIu64 " Hnext=[%" PRId64 ",%" PRId64
           "] hash=%016" PRIx64 " time G=%.1fs memo=%.1fs scan=%.1fs total=%.1fs\n",
           step, c0, f, st.maxdiff, st.argmax, st.mindiff, st.nonneg, (double)st.maxfine / (double)(i64(1) << f),
           st.argfine, st.hmin, st.hmax, st.hash, tG, tM, tS, now_s() - t0);
    if (st.maxdiff < 0) {
      verified_step = step;
      break;
    }
  }

  if (!a.h_out.empty()) write_raw(a.h_out, H, NS * 4);
  if (fine) write_raw(a.fine_out, fine, NS * 8);

  if (verified_step >= 0) {
    printf("RESULT VERIFIED step=%d max_diff=%" PRId64
           ": H_%d satisfies ceil(T H_%d) - H_%d <= %" PRId64 " on all 2^%d states (drift <= %" PRId64 "/%" PRId64
           " per step)\n",
           verified_step, last.maxdiff, verified_step, verified_step, verified_step, last.maxdiff, M.B, last.maxdiff,
           M.S);
    return 0;
  }
  printf("RESULT NOT_VERIFIED steps=%d last_max_diff=%s\n", a.steps,
         a.steps > 0 ? std::to_string(last.maxdiff).c_str() : "none");
  return 3;
}
