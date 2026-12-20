// Independent C++20 exact-integer verifier for `certificates/higher-mahler-measure/`.
//
// Verifies `SubgoldenFourTermCoverHolds` (`TruthMines.HigherMahlerMeasure.SubgoldenFourTermVerifier`)
// using 100% exact 128-bit / 256-bit integer arithmetic (zero floating-point operations):
//   1. Compiles every 2D and 1D trigonometric SOS certificate in `sos_certs.json` via direct 3D
//      exact integer polynomial cross-correlation (\sum_j Q_j * conj(Q_j)) together with the exact
//      base-2^96 carry guards (`checkTrig3Kron`), tail monotonicity, Schur sign checks, and exact
//      ceiling conversion (`compileFullCert` + `checkGroupedCertMeta`).
//   2. Verifies the 5D K-d tree covers in `kdtree_witness.txt` over normalized Branch `A2`
//      (`(a_i, b_i) = (1, 1)`, `m_lo = 1187500`) and Branch `B` (`(a_i, b_i) = (1, 0)`,
//      `m_lo = 1280776`) using exact Euclidean floor division matching Lean's `Int.ediv`.

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <optional>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
#include <zlib.h>

namespace {

std::string read_text_or_gz(const std::string& path) {
  gzFile gf = gzopen(path.c_str(), "rb");
  if (!gf) {
    std::cerr << "CPP_VERIFICATION_FAILED: cannot open " << path << "\n";
    std::exit(1);
  }
  std::string out;
  char buf[65536];
  int n = 0;
  while ((n = gzread(gf, buf, sizeof(buf))) > 0) {
    out.append(buf, static_cast<size_t>(n));
  }
  int errnum = 0;
  const char* errstr = gzerror(gf, &errnum);
  if (n < 0 || (errnum != Z_OK && errnum != Z_STREAM_END)) {
    std::string em = errstr ? errstr : "gzread error";
    gzclose(gf);
    std::cerr << "CPP_VERIFICATION_FAILED: " << em << "\n";
    std::exit(1);
  }
  gzclose(gf);
  return out;
}

using i128 = __int128_t;
using u128 = __uint128_t;

constexpr i128 D_SCALE = 1000000;
constexpr i128 D2_SCALE = 1000000000000LL;
constexpr i128 D3_SCALE = D_SCALE * D2_SCALE;
constexpr i128 D4_SCALE = D2_SCALE * D2_SCALE;
constexpr i128 SOS_SCALE_S2 = 5760000000000LL;
constexpr u128 KRON_BASE = static_cast<u128>(1) << 96;

[[noreturn]] void fail(const std::string& msg) {
  std::cerr << "CPP_VERIFICATION_FAILED: " << msg << "\n";
  std::exit(1);
}

void require_cond(bool cond, const std::string& msg) {
  if (!cond) fail(msg);
}

// Exact Euclidean division matching Lean `Int.ediv(a, b)` for strictly positive `b > 0`.
inline i128 ediv_pos(i128 a, i128 b) {
  if (b <= 0) fail("non-positive divisor in ediv_pos");
  i128 q = a / b;
  i128 r = a % b;
  if (r < 0) q -= 1;
  return q;
}

inline i128 iabs128(i128 x) { return x < 0 ? -x : x; }

// Exact 256-bit unsigned integer for `(D * num * num) / (den * den)` in `boxAuxD` (~198 bits).
struct U256 {
  u128 hi = 0;
  u128 lo = 0;
};

inline bool u256_ge(const U256& a, const U256& b) {
  return (a.hi > b.hi) || (a.hi == b.hi && a.lo >= b.lo);
}

inline U256 u256_sub(const U256& a, const U256& b) {
  u128 lo = a.lo - b.lo;
  u128 borrow = (a.lo < b.lo) ? 1 : 0;
  return U256{a.hi - b.hi - borrow, lo};
}

inline U256 u256_shl1(const U256& a) {
  return U256{(a.hi << 1) | (a.lo >> 127), a.lo << 1};
}

inline U256 u256_mul128(u128 x, u128 y) {
  u128 x_lo = static_cast<uint64_t>(x);
  u128 x_hi = x >> 64;
  u128 y_lo = static_cast<uint64_t>(y);
  u128 y_hi = y >> 64;

  u128 p0 = x_lo * y_lo;
  u128 p1 = x_lo * y_hi;
  u128 p2 = x_hi * y_lo;
  u128 p3 = x_hi * y_hi;

  u128 mid = (p0 >> 64) + static_cast<uint64_t>(p1) + static_cast<uint64_t>(p2);
  u128 hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
  u128 lo = (p0 & 0xFFFFFFFFFFFFFFFFULL) | (mid << 64);
  return U256{hi, lo};
}

inline U256 u256_mul_u64(const U256& a, uint64_t k) {
  U256 lo_part = u256_mul128(a.lo, k);
  U256 hi_part = u256_mul128(a.hi, k);
  require_cond(hi_part.hi == 0, "U256 overflow in u256_mul_u64");
  u128 new_hi = lo_part.hi + hi_part.lo;
  require_cond(new_hi >= lo_part.hi, "U256 carry overflow in u256_mul_u64");
  return U256{new_hi, lo_part.lo};
}

inline u128 u256_div_to_u128(const U256& num, const U256& den) {
  require_cond(den.hi != 0 || den.lo != 0, "U256 division by zero");
  U256 rem{0, 0};
  U256 quot{0, 0};
  for (int bit = 255; bit >= 0; --bit) {
    rem = u256_shl1(rem);
    u128 bit_val = (bit >= 128) ? ((num.hi >> (bit - 128)) & 1) : ((num.lo >> bit) & 1);
    rem.lo |= bit_val;
    if (u256_ge(rem, den)) {
      rem = u256_sub(rem, den);
      if (bit >= 128) {
        quot.hi |= (static_cast<u128>(1) << (bit - 128));
      } else {
        quot.lo |= (static_cast<u128>(1) << bit);
      }
    }
  }
  require_cond(quot.hi == 0, "U256 quotient exceeds u128");
  return quot.lo;
}

constexpr std::array<std::pair<int, int>, 10> TEN_SLOPES = {{
    {3, 1}, {4, 1}, {5, 1}, {6, 1}, {7, 1},
    {8, 1}, {5, 2}, {7, 2}, {7, 3}, {8, 3},
}};

struct GSpec {
  int m;
  int n;
  bool is_sin;
};

constexpr std::array<GSpec, 52> G_SPECS = {{
    {2, 0, false},  {2, 0, true},   {3, 0, false},  {3, 0, true},   {4, 0, false},  {4, 0, true},
    {-4, 1, false}, {-4, 1, true},  {-3, 1, false}, {-3, 1, true},  {-2, 1, false}, {-2, 1, true},
    {-1, 1, false}, {-1, 1, true},  {0, 1, false},  {0, 1, true},   {1, 1, false},  {1, 1, true},
    {-4, 2, false}, {-4, 2, true},  {-3, 2, false}, {-3, 2, true},  {-2, 2, false}, {-2, 2, true},
    {-1, 2, false}, {-1, 2, true},  {0, 2, false},  {0, 2, true},   {1, 2, false},  {1, 2, true},
    {2, 2, false},  {2, 2, true},   {3, 2, false},  {3, 2, true},
    {-4, 3, false}, {-4, 3, true},  {-3, 3, false}, {-3, 3, true},  {-2, 3, false}, {-2, 3, true},
    {-1, 3, false}, {-1, 3, true},  {0, 3, false},  {0, 3, true},   {1, 3, false},  {1, 3, true},
    {2, 3, false},  {2, 3, true},   {3, 3, false},  {3, 3, true},   {4, 3, false},  {4, 3, true},
}};

inline i128 parity_sgn(i128 e) {
  i128 r = e % 2;
  return (r == 0) ? 1 : -1;
}

inline std::optional<std::tuple<int, int, int, int>> mode_label(int mode_m) {
  if (mode_m <= 0 || mode_m > 40) return std::nullopt;
  int j = mode_m - 1;
  auto [p, q] = TEN_SLOPES[j / 4];
  int ab = j % 4;
  return std::make_tuple(p, q, ab / 2, ab % 2);
}

inline u128 fast_hypot_ceil(i128 ac, i128 bs) {
  u128 aa = static_cast<u128>(iabs128(ac));
  u128 bb = static_cast<u128>(iabs128(bs));
  u128 s = aa * aa + bb * bb;
  if (s == 0) return 0;
  u128 g0 = aa + bb;
  u128 g = g0;
  u128 sm1 = s - 1;
  for (int it = 0; it < 24; ++it) {
    if (g == 0) break;
    u128 nxt = (g + sm1 / g) / 2;
    if (g <= nxt) break;
    g = nxt;
  }
  u128 cand = g + 1;
  return (s <= cand * cand) ? cand : g0;
}

using Key3 = std::tuple<int, int, int>;
using PolyMap = std::map<Key3, std::pair<i128, i128>>;

inline void trig3_add(PolyMap& poly, i128& c0, int da, int db, int dc, i128 ac, i128 bs) {
  if (da == 0 && db == 0 && dc == 0) {
    c0 += ac;
    return;
  }
  Key3 k{da, db, dc};
  if (k < Key3{0, 0, 0}) {
    k = Key3{-da, -db, -dc};
    bs = -bs;
  }
  auto it = poly.find(k);
  if (it == poly.end()) {
    if (ac != 0 || bs != 0) poly.emplace(k, std::make_pair(ac, bs));
  } else {
    it->second.first += ac;
    it->second.second += bs;
    if (it->second.first == 0 && it->second.second == 0) poly.erase(it);
  }
}

struct BasisTerm4 {
  i128 re6;
  i128 im6;
  int ma;
  int ng;
};

std::vector<std::pair<int, std::vector<BasisTerm4>>> f_basis_specs(i128 ca0_m, i128 cb0_m) {
  constexpr i128 M6 = 1000000;
  auto zm = [&](int m) {
    return std::vector<std::tuple<i128, int, int>>{{M6, -(m + 1), 0}, {ca0_m * 1000, -m, 0}};
  };
  auto orient4 = [&](const std::vector<std::tuple<i128, int, int>>& zs) {
    std::vector<std::vector<BasisTerm4>> out(4);
    for (auto [c, ma, ng] : zs) {
      out[0].push_back({c, 0, ma, ng});
      out[1].push_back({-c, 0, ma, ng});
      out[2].push_back({0, -c, ma, ng});
      out[3].push_back({0, c, ma, ng});
    }
    return out;
  };

  std::vector<std::pair<int, std::vector<BasisTerm4>>> specs;
  for (int ma : {0, 1, -1, -2, -3, -4}) specs.push_back({0, {{M6, 0, ma, -1}}});
  specs.push_back({0, {{M6, 0, 0, -2}}});
  for (int m : {1, 2, 3, 4}) specs.push_back({0, {{M6, 0, -m, -2}}});
  specs.push_back({0, {{M6, 0, 0, -3}}});
  for (int m : {1, 2, 3, 4}) specs.push_back({0, {{M6, 0, -m, -3}}});

  // n = 1
  specs.push_back({1, {{M6, 0, 0, 0}}});
  specs.push_back({1, {{M6, 0, -1, 0}}});
  for (int m : {1, 2, 3, 4}) specs.push_back({1, {{M6, 0, m, 0}}});
  specs.push_back({1, {{M6, 0, 0, -1}}});
  specs.push_back({1, {{M6, 0, 1, -1}}});
  for (int m : {1, 2, 3, 4}) specs.push_back({1, {{M6, 0, -m, -1}}});
  specs.push_back({1, {{M6, 0, 0, 1}}});
  specs.push_back({1, {{M6, 0, 0, -2}}});
  specs.push_back({1, {{M6, 0, -1, 1}, {-M6, 0, 1, -2}}});
  for (int m : {1, 2, 3}) {
    specs.push_back({1, {{M6, 0, m, 1}}});
    specs.push_back({1, {{M6, 0, -m, -2}}});
  }
  for (int m : {1, 2, 3}) {
    for (auto& v : orient4(zm(m))) specs.push_back({1, std::move(v)});
  }

  // n = 2
  specs.push_back({2, {{M6, 0, 0, 0}}});
  specs.push_back({2, {{M6, 0, -1, 0}}});
  for (int m : {1, 2, 3, 4}) specs.push_back({2, {{M6, 0, m, 0}}});
  specs.push_back({2, {{M6, 0, 0, -2}}});
  specs.push_back({2, {{M6, 0, 1, -2}}});
  for (int m : {1, 2, 3, 4}) specs.push_back({2, {{M6, 0, -m, -2}}});
  specs.push_back({2, {{M6, 0, 0, 1}}});
  specs.push_back({2, {{M6, 0, 0, -3}}});
  specs.push_back({2, {{M6, 0, -1, 1}, {-M6, 0, 1, -3}}});
  for (int m : {1, 2, 3}) {
    specs.push_back({2, {{M6, 0, m, 1}}});
    specs.push_back({2, {{M6, 0, -m, -3}}});
  }
  std::vector<std::tuple<i128, int, int>> zsch = {
      {M6 + ca0_m * cb0_m, 0, -1}, {ca0_m * 1000, 1, -1}, {cb0_m * 1000, -1, -1}};
  for (auto& v : orient4(zsch)) specs.push_back({2, std::move(v)});

  // n = 3
  specs.push_back({3, {{M6, 0, 0, 0}}});
  specs.push_back({3, {{M6, 0, 0, -3}}});
  specs.push_back({3, {{M6, 0, -1, 0}, {-M6, 0, 1, -3}}});
  for (int m : {1, 2, 3, 4}) {
    specs.push_back({3, {{M6, 0, m, 0}}});
    specs.push_back({3, {{M6, 0, -m, -3}}});
  }
  return specs;
}

void build_f_exact_s2(i128 ca0_m, i128 cb0_m, const std::vector<i128>& cn_k, i128& f0, PolyMap& f_poly) {
  f0 = 0;
  f_poly.clear();
  auto specs = f_basis_specs(ca0_m, cb0_m);
  require_cond(specs.size() == 85 && cn_k.size() == 85, "f_basis_specs size mismatch");
  for (size_t i = 0; i < 85; ++i) {
    i128 ck = cn_k[i];
    if (ck == 0) continue;
    int np_ = specs[i].first;
    for (const auto& t : specs[i].second) {
      trig3_add(f_poly, f0, t.ma, t.ng, np_, ck * t.re6 * 576, -ck * t.im6 * 576);
    }
  }
}

i128 exact_n2g_num_k2(int mode_m, const std::vector<i128>& gc_k) {
  auto lbl = mode_label(mode_m);
  if (!lbl.has_value()) {
    i128 s = 0;
    for (i128 x : gc_k) s += x * x;
    return s;
  }
  auto [p, q, a0, b0] = *lbl;
  std::map<int, i128> bkts;
  for (size_t i = 0; i < 52; ++i) {
    i128 gk = gc_k[i];
    const auto& sp = G_SPECS[i];
    if (sp.is_sin && gk != 0) {
      int k = (sp.n == 0) ? (sp.m * q) : (sp.n * p - sp.m * q);
      i128 v = (sp.n == 0) ? (parity_sgn(static_cast<i128>(sp.m) * a0) * gk)
                           : (-parity_sgn(static_cast<i128>(sp.m) * a0 + static_cast<i128>(sp.n) * b0) * gk);
      bkts[k] += v;
    }
  }
  i128 tot = 0;
  for (const auto& kv : bkts) tot += kv.second * kv.second;
  return tot;
}

inline i128 rhs_d2_ceil(i128 u_s2, i128 n2g_k2, i128 lam_k) {
  i128 u_d2 = ediv_pos(25 * u_s2 + 143, 144);
  i128 g_d2 = ediv_pos(static_cast<i128>(100000000LL) * n2g_k2 + 8 * lam_k - 1, 8 * lam_k);
  return u_d2 + g_d2;
}

// Direct 3D grid cross-correlation SOS verifier (algorithmically independent of 1D big-int Kronecker).
bool check_trig3_direct_3d(int d1, int d2, int d3, i128 r0, const PolyMap& poly,
                           const std::vector<std::vector<int64_t>>& cols) {
  if (d1 < 0 || d2 < 0 || d3 < 0) return false;
  int m_tot = (d1 + 1) * (d2 + 1) * (d3 + 1);
  int s2 = 2 * d2 + 1;
  int s3 = 2 * d3 + 1;
  int n_max = (d1 * s2 + d2) * s3 + d3;

  std::vector<i128> targ_re(n_max + 1, 0);
  std::vector<i128> targ_im(n_max + 1, 0);
  u128 tre_p1 = 0, tre_n1 = 0, tim_p1 = 0, tim_n1 = 0;

  for (const auto& kv : poly) {
    auto [da, db, dc] = kv.first;
    auto [ac, bs] = kv.second;
    if (std::abs(db) > d2 || std::abs(dc) > d3) return false;
    int slot = (da * s2 + db) * s3 + dc;
    if (slot <= 0 || slot > n_max) return false;
    targ_re[slot] = ac;
    targ_im[slot] = bs;
    if (ac >= 0) tre_p1 += static_cast<u128>(ac);
    else tre_n1 += static_cast<u128>(-ac);
    if (bs >= 0) tim_p1 += static_cast<u128>(bs);
    else tim_n1 += static_cast<u128>(-bs);
  }

  int m2 = d2 + 1;
  int m3 = d3 + 1;
  std::vector<int> ks(m_tot);
  for (int u = 0; u < m_tot; ++u) {
    int c = u % m3;
    int b = (u / m3) % m2;
    int a = u / (m2 * m3);
    ks[u] = (a * s2 + b) * s3 + c;
  }

  std::vector<i128> sos_re(n_max + 1, 0);
  std::vector<i128> sos_im(n_max + 1, 0);
  i128 c0_sos = 0;
  u128 re_pos_1 = 0, re_neg_1 = 0, im_pos_1 = 0, im_neg_1 = 0;

  for (const auto& col : cols) {
    if (static_cast<int>(col.size()) != 2 * m_tot) return false;
    u128 sxp = 0, sxm = 0, syp = 0, sym = 0;
    for (int u = 0; u < m_tot; ++u) {
      int64_t re_i = col[2 * u];
      int64_t im_i = col[2 * u + 1];
      if (re_i < -2147483648LL || re_i >= 2147483648LL ||
          im_i < -2147483648LL || im_i >= 2147483648LL) {
        return false;
      }
      i128 ru = static_cast<i128>(re_i);
      i128 iu = static_cast<i128>(im_i);
      c0_sos += ru * ru + iu * iu;
      if (ru >= 0) sxp += static_cast<u128>(ru);
      else sxm += static_cast<u128>(-ru);
      if (iu >= 0) syp += static_cast<u128>(iu);
      else sym += static_cast<u128>(-iu);

      int ku = ks[u];
      for (int v = 0; v < u; ++v) {
        i128 rv = static_cast<i128>(col[2 * v]);
        i128 iv = static_cast<i128>(col[2 * v + 1]);
        int diff = ku - ks[v];
        sos_re[diff] += ru * rv + iu * iv;
        sos_im[diff] += ru * iv - iu * rv;
      }
    }
    re_pos_1 += sxp * sxp + sxm * sxm + syp * syp + sym * sym;
    re_neg_1 += 2 * sxp * sxm + 2 * syp * sym;
    im_pos_1 += sxp * syp + sxm * sym + syp * sxm + sym * sxp;
    im_neg_1 += sxp * sym + sxm * syp + syp * sxp + sym * sxm;
  }

  if (!(tre_p1 + 2 * re_neg_1 + 1 <= KRON_BASE &&
        tre_n1 + 2 * re_pos_1 + 1 <= KRON_BASE &&
        tim_p1 + 2 * im_neg_1 + 1 <= KRON_BASE &&
        tim_n1 + 2 * im_pos_1 + 1 <= KRON_BASE)) {
    return false;
  }

  i128 tail = 0;
  for (int s = 1; s <= n_max; ++s) {
    tail += iabs128(targ_re[s] - 2 * sos_re[s]) + iabs128(targ_im[s] - 2 * sos_im[s]);
  }
  return tail <= (r0 - c0_sos);
}

struct FullCertInput {
  bool is1d = false;
  int mode_m = 0;
  int mw_th = 0;
  int mp_th = 0;
  i128 a_i = 0;
  i128 b_i = 0;
  i128 pk0_m = 0;
  i128 ca0_m = 0;
  i128 cb0_m = 0;
  std::vector<i128> cn_k;
  std::vector<i128> gc_k;
  i128 C2_k = 0;
  i128 lam_k = 0;
  int K_U = 0;
  i128 cloc_d = 0;
  i128 w0_s2 = 0;
  std::vector<std::array<i128, 4>> w_terms;
  i128 p0_s2 = 0;
  std::vector<std::array<i128, 4>> p_terms;
  std::vector<std::vector<int64_t>> cols_A;
  std::vector<std::vector<int64_t>> cols_B;
};

struct GroupedCert {
  i128 a_i, b_i, pk0_u, ca0_u, cb0_u, C2_u, lam_u;
  i128 c_invM1, c_invM2, c_invM3, c_invM4, c_invM6;
  i128 c_hka, c_hkb, c_Phik, c_sch_lb, c_sch_ub, c_sch_rad_tot, c_sch_shift_tot;
  std::array<std::optional<i128>, 41> rhs_41;
  std::optional<i128> mx;
};

GroupedCert compile_full_cert(const FullCertInput& fc, i128 exp_a_i, i128 exp_b_i) {
  require_cond(fc.a_i == exp_a_i && fc.b_i == exp_b_i, "unexpected (a_i, b_i)");
  require_cond(fc.cn_k.size() == 85 && fc.gc_k.size() == 52, "invalid cn_k / gc_k lengths");
  require_cond(fc.C2_k > 0 && fc.lam_k > 0 && fc.cloc_d >= 0 && fc.K_U >= 2 && (fc.K_U % 2 == 0),
               "invalid scalar parameters in FullCertData");
  if (!fc.is1d) {
    for (const auto& t : fc.p_terms) {
      require_cond((t[0] != 0 || t[1] != 0) && iabs128(t[0]) <= 8 && iabs128(t[1]) <= 4,
                   "2D p_terms out of range");
    }
  } else {
    for (const auto& t : fc.p_terms) {
      require_cond(t[0] > 0, "1D p_terms mt <= 0");
    }
  }
  for (int i = 0; i < 12; ++i) require_cond(fc.cn_k[37 + i] >= 0, "Schur shift sign violation");
  for (int i = 0; i < 4; ++i) require_cond(fc.cn_k[70 + i] >= 0, "Schur radius sign violation");

  i128 f0 = 0;
  PolyMap f_poly;
  build_f_exact_s2(fc.ca0_m, fc.cb0_m, fc.cn_k, f0, f_poly);

  i128 ku = fc.K_U;
  i128 u0_int = (3 * ku) / 2;
  std::vector<std::pair<int, i128>> t1 = {
      {1, ku * 75 * (SOS_SCALE_S2 / 64)},
      {3, -ku * 25 * (SOS_SCALE_S2 / 384)},
      {5, ku * 3 * (SOS_SCALE_S2 / 640)},
  };
  std::vector<std::pair<int, i128>> e1 = {
      {0, ku * 55 * (SOS_SCALE_S2 / 24)},  {1, -ku * 86 * (SOS_SCALE_S2 / 24)},
      {2, ku * 40 * (SOS_SCALE_S2 / 24)},  {3, -ku * 10 * (SOS_SCALE_S2 / 24)},
      {4, ku * 1 * (SOS_SCALE_S2 / 24)},
  };
  i128 k2 = ku * ku;
  std::vector<std::pair<int, i128>> q2 = {
      {0, k2 * 5 * (SOS_SCALE_S2 / 2)},
      {1, -k2 * 8 * (SOS_SCALE_S2 / 3)},
      {2, k2 * (SOS_SCALE_S2 / 6)},
  };
  std::vector<std::pair<int, i128>> dc_env = {
      {0, -65 * (SOS_SCALE_S2 / 32)}, {1, 223 * (SOS_SCALE_S2 / 64)},
      {2, -67 * (SOS_SCALE_S2 / 32)}, {3, 49 * (SOS_SCALE_S2 / 64)},
      {4, -1 * (SOS_SCALE_S2 / 8)},
  };

  i128 sum_abs_gc = 0;
  for (i128 g : fc.gc_k) sum_abs_gc += iabs128(g);

  i128 w_l1_s2 = iabs128(fc.w0_s2);
  for (const auto& t : fc.w_terms) w_l1_s2 += static_cast<i128>(fast_hypot_ceil(t[2], t[3]));
  i128 phi0_ub_s2 = (2 * iabs128(fc.pk0_m) * sum_abs_gc) * 576000 +
                    (4 * fc.C2_k * fc.pk0_m * fc.pk0_m) * 576;
  i128 p_osc_l1_s2 = 0;
  for (const auto& t : fc.p_terms) p_osc_l1_s2 += static_cast<i128>(fast_hypot_ceil(t[2], t[3]));

  std::array<std::optional<i128>, 41> rhs_41;

  if (!fc.is1d) {
    i128 sta_c0 = fc.w0_s2 - f0;
    PolyMap sta_poly;
    for (const auto& t : fc.w_terms) {
      trig3_add(sta_poly, sta_c0, static_cast<int>(t[0]), static_cast<int>(t[1]), 0, t[2], t[3]);
    }
    for (const auto& kv : f_poly) {
      auto [da, db, dc] = kv.first;
      trig3_add(sta_poly, sta_c0, da, db, dc, -kv.second.first, -kv.second.second);
    }
    require_cond(check_trig3_direct_3d(7, 3, 3, sta_c0, sta_poly, fc.cols_A), "2D Stage A SOS failed");

    i128 b1_ub_e7 = 1000 * sum_abs_gc + 4 * fc.C2_k * iabs128(fc.pk0_m);
    i128 tail_s2 = w_l1_s2 + b1_ub_e7 * u0_int * 576000 -
                   fc.C2_k * u0_int * u0_int * 576000000LL + phi0_ub_s2;
    require_cond(b1_ub_e7 <= 2 * u0_int * fc.C2_k * 1000, "2D B1_ub slope dominance failed");
    require_cond(tail_s2 <= fc.p0_s2 - p_osc_l1_s2, "2D tail dominance failed");

    i128 hb_c0 = fc.w0_s2 - 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576;
    PolyMap hb_poly;
    for (const auto& t : fc.w_terms) {
      int ma = static_cast<int>(t[0]);
      int ng = static_cast<int>(t[1]);
      trig3_add(hb_poly, hb_c0, ma, ng, ng * fc.K_U, t[2], t[3]);
    }
    i128 b1_c0 = 0;
    PolyMap b1_poly;
    for (size_t i = 0; i < 52; ++i) {
      i128 gk = fc.gc_k[i];
      if (gk == 0) continue;
      const auto& sp = G_SPECS[i];
      if (sp.is_sin) trig3_add(b1_poly, b1_c0, sp.m, -sp.n, 0, 0, -gk * 1000);
      else trig3_add(b1_poly, b1_c0, sp.m, -sp.n, 0, -gk * 1000, 0);
    }
    trig3_add(b1_poly, b1_c0, 1, 0, 0, 0, 4 * fc.C2_k * fc.pk0_m);

    for (const auto& kv : b1_poly) {
      auto [da, db, _] = kv.first;
      auto [ac7, bs7] = kv.second;
      for (auto [kp, cp_s2] : t1) {
        i128 unit = ediv_pos(cp_s2, 20000000);
        trig3_add(hb_poly, hb_c0, da, db, kp, -bs7 * unit, ac7 * unit);
        trig3_add(hb_poly, hb_c0, da, db, -kp, bs7 * unit, -ac7 * unit);
      }
    }
    for (auto [kp, cp_s2] : e1) {
      trig3_add(hb_poly, hb_c0, 0, 0, kp, b1_ub_e7 * ediv_pos(cp_s2, 10000000), 0);
    }
    for (auto [kp, cp_s2] : q2) {
      trig3_add(hb_poly, hb_c0, 0, 0, kp, -fc.C2_k * ediv_pos(cp_s2, 10000), 0);
    }
    trig3_add(hb_poly, hb_c0, 2, 0, 0, 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576, 0);
    for (size_t i = 0; i < 52; ++i) {
      i128 gk = fc.gc_k[i];
      if (gk == 0) continue;
      const auto& sp = G_SPECS[i];
      i128 cg = 2 * fc.pk0_m * gk * 288000;
      if (sp.is_sin) {
        trig3_add(hb_poly, hb_c0, 1 - sp.m, sp.n, 0, cg, 0);
        trig3_add(hb_poly, hb_c0, 1 + sp.m, -sp.n, 0, -cg, 0);
      } else {
        trig3_add(hb_poly, hb_c0, 1 + sp.m, -sp.n, 0, 0, cg);
        trig3_add(hb_poly, hb_c0, 1 - sp.m, sp.n, 0, 0, cg);
      }
    }
    if (fc.cloc_d > 0) {
      for (auto [kp, cp_s2] : dc_env) {
        trig3_add(hb_poly, hb_c0, 0, 0, kp, fc.cloc_d * ediv_pos(cp_s2, 10), 0);
      }
    }
    i128 stb_c0 = fc.p0_s2 - hb_c0;
    PolyMap stb_poly;
    for (const auto& t : fc.p_terms) {
      trig3_add(stb_poly, stb_c0, static_cast<int>(t[0]), static_cast<int>(t[1]), 0, t[2], t[3]);
    }
    for (const auto& kv : hb_poly) {
      auto [d1, d2, d3] = kv.first;
      trig3_add(stb_poly, stb_c0, d1, d2, d3, -kv.second.first, -kv.second.second);
    }
    require_cond(check_trig3_direct_3d(8, 4, 3 * fc.K_U, stb_c0, stb_poly, fc.cols_B), "2D Stage B SOS failed");

    for (int mm = 0; mm < 41; ++mm) {
      i128 u_m_s2 = fc.p0_s2;
      auto lbl = mode_label(mm);
      if (lbl.has_value()) {
        auto [pm, qm, a0m, b0m] = *lbl;
        for (const auto& t : fc.p_terms) {
          if (t[0] * qm + t[1] * pm == 0) {
            u_m_s2 += parity_sgn(t[0] * a0m + t[1] * b0m) * t[2];
          }
        }
      }
      rhs_41[mm] = rhs_d2_ceil(u_m_s2, exact_n2g_num_k2(mm, fc.gc_k), fc.lam_k);
    }
  } else {
    auto lbl = mode_label(fc.mode_m);
    require_cond(lbl.has_value(), "invalid 1D mode_m");
    auto [p, q, a0, b0] = *lbl;

    i128 f1_c0 = f0;
    PolyMap f1_poly;
    for (const auto& kv : f_poly) {
      auto [ma, ng, np_] = kv.first;
      i128 sgn = parity_sgn(static_cast<i128>(ma) * a0);
      trig3_add(f1_poly, f1_c0, ma * q, ng, np_, kv.second.first * sgn, kv.second.second * sgn);
    }
    i128 sta_c0 = fc.w0_s2 - f1_c0;
    PolyMap sta_poly;
    for (const auto& t : fc.w_terms) {
      trig3_add(sta_poly, sta_c0, static_cast<int>(t[0]), static_cast<int>(t[1]), 0, t[2], t[3]);
    }
    for (const auto& kv : f1_poly) {
      auto [da, db, dc] = kv.first;
      trig3_add(sta_poly, sta_c0, da, db, dc, -kv.second.first, -kv.second.second);
    }
    require_cond(check_trig3_direct_3d(fc.mw_th, 3, 3, sta_c0, sta_poly, fc.cols_A), "1D Stage A SOS failed");

    i128 b1_c0 = 0;
    PolyMap b1_poly;
    for (size_t i = 0; i < 52; ++i) {
      i128 gk = fc.gc_k[i];
      if (gk == 0) continue;
      const auto& sp = G_SPECS[i];
      i128 sgn = parity_sgn(static_cast<i128>(sp.m) * a0 - static_cast<i128>(sp.n) * b0);
      int fr = sp.m * q - sp.n * p;
      if (sp.is_sin) trig3_add(b1_poly, b1_c0, fr, 0, 0, 0, -gk * 1000 * sgn);
      else trig3_add(b1_poly, b1_c0, fr, 0, 0, -gk * 1000 * sgn, 0);
    }
    trig3_add(b1_poly, b1_c0, q, 0, 0, 0, 4 * fc.C2_k * fc.pk0_m * parity_sgn(a0));
    i128 b1_ub_e7 = iabs128(b1_c0);
    for (const auto& kv : b1_poly) {
      b1_ub_e7 += static_cast<i128>(fast_hypot_ceil(kv.second.first, kv.second.second));
    }
    i128 tail_s2 = w_l1_s2 + b1_ub_e7 * u0_int * 576000 -
                   fc.C2_k * u0_int * u0_int * 576000000LL + phi0_ub_s2;
    require_cond(b1_ub_e7 <= 2 * u0_int * fc.C2_k * 1000, "1D B1_ub slope dominance failed");
    require_cond(tail_s2 <= fc.p0_s2 - p_osc_l1_s2, "1D tail dominance failed");

    i128 hb_c0 = fc.w0_s2 - 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576;
    PolyMap hb_poly;
    for (const auto& t : fc.w_terms) {
      int mt = static_cast<int>(t[0]);
      int ng = static_cast<int>(t[1]);
      i128 sgn = parity_sgn(static_cast<i128>(ng) * b0);
      trig3_add(hb_poly, hb_c0, mt + ng * p, 0, ng * fc.K_U, t[2] * sgn, t[3] * sgn);
    }
    if (b1_c0 != 0) {
      for (auto [kp, cp_s2] : t1) {
        i128 unit = ediv_pos(cp_s2, 20000000);
        trig3_add(hb_poly, hb_c0, 0, 0, kp, 0, b1_c0 * unit);
        trig3_add(hb_poly, hb_c0, 0, 0, -kp, 0, -b1_c0 * unit);
      }
    }
    for (const auto& kv : b1_poly) {
      int dt = std::get<0>(kv.first);
      auto [ac7, bs7] = kv.second;
      for (auto [kp, cp_s2] : t1) {
        i128 unit = ediv_pos(cp_s2, 20000000);
        trig3_add(hb_poly, hb_c0, dt, 0, kp, -bs7 * unit, ac7 * unit);
        trig3_add(hb_poly, hb_c0, dt, 0, -kp, bs7 * unit, -ac7 * unit);
      }
    }
    for (auto [kp, cp_s2] : e1) {
      trig3_add(hb_poly, hb_c0, 0, 0, kp, b1_ub_e7 * ediv_pos(cp_s2, 10000000), 0);
    }
    for (auto [kp, cp_s2] : q2) {
      trig3_add(hb_poly, hb_c0, 0, 0, kp, -fc.C2_k * ediv_pos(cp_s2, 10000), 0);
    }
    trig3_add(hb_poly, hb_c0, 2 * q, 0, 0, 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576, 0);
    i128 s_al = 2 * fc.pk0_m * parity_sgn(a0);
    for (size_t i = 0; i < 52; ++i) {
      i128 gk = fc.gc_k[i];
      if (gk == 0) continue;
      const auto& sp = G_SPECS[i];
      i128 sgn = parity_sgn(static_cast<i128>(sp.m) * a0 - static_cast<i128>(sp.n) * b0);
      int fr = sp.m * q - sp.n * p;
      i128 cg = gk * sgn * s_al * 288000;
      if (sp.is_sin) {
        trig3_add(hb_poly, hb_c0, q - fr, 0, 0, cg, 0);
        trig3_add(hb_poly, hb_c0, q + fr, 0, 0, -cg, 0);
      } else {
        trig3_add(hb_poly, hb_c0, q + fr, 0, 0, 0, cg);
        trig3_add(hb_poly, hb_c0, q - fr, 0, 0, 0, cg);
      }
    }
    if (fc.cloc_d > 0) {
      for (auto [kp, cp_s2] : dc_env) {
        trig3_add(hb_poly, hb_c0, 0, 0, kp, fc.cloc_d * ediv_pos(cp_s2, 10), 0);
      }
    }
    i128 stb_c0 = fc.p0_s2 - hb_c0;
    PolyMap stb_poly;
    for (const auto& t : fc.p_terms) {
      trig3_add(stb_poly, stb_c0, static_cast<int>(t[0]), 0, 0, t[2], t[3]);
    }
    for (const auto& kv : hb_poly) {
      int d1 = std::get<0>(kv.first);
      int d3 = std::get<2>(kv.first);
      trig3_add(stb_poly, stb_c0, d1, 0, d3, -kv.second.first, -kv.second.second);
    }
    require_cond(check_trig3_direct_3d(fc.mp_th, 0, 3 * fc.K_U, stb_c0, stb_poly, fc.cols_B), "1D Stage B SOS failed");

    i128 rval = rhs_d2_ceil(fc.p0_s2, exact_n2g_num_k2(fc.mode_m, fc.gc_k), fc.lam_k);
    for (int mm = 0; mm < 41; ++mm) {
      if (mm == fc.mode_m) rhs_41[mm] = rval;
      else rhs_41[mm] = std::nullopt;
    }
  }

  auto cu = [&](int idx) -> i128 { return fc.cn_k[idx] * 100; };
  i128 ab_d = fc.a_i - fc.b_i;
  GroupedCert gc{};
  gc.a_i = fc.a_i;
  gc.b_i = fc.b_i;
  gc.pk0_u = fc.pk0_m * 1000;
  gc.ca0_u = fc.ca0_m * 1000;
  gc.cb0_u = fc.cb0_m * 1000;
  gc.C2_u = fc.C2_k * 100;
  gc.lam_u = fc.lam_k * 100;
  gc.c_invM1 = cu(16) + cu(22);
  gc.c_invM2 = cu(0) + cu(49) + cu(50) * ab_d + cu(55) - cu(56) * ab_d;
  gc.c_invM3 = cu(28) + cu(29) + cu(30) * ab_d + cu(74) + cu(75) + cu(76) * (3 * ab_d);
  gc.c_invM4 = cu(6) + cu(61) + cu(62) + cu(63) * (2 * ab_d);
  gc.c_invM6 = cu(11);
  gc.c_hka = cu(17);
  gc.c_hkb = cu(23);
  gc.c_Phik = cu(1) + cu(50) + cu(56);
  gc.c_sch_lb = cu(70);
  gc.c_sch_ub = cu(71);
  gc.c_sch_rad_tot = cu(70) + cu(71) + cu(72) + cu(73);
  gc.c_sch_shift_tot = 0;
  for (int i = 0; i < 12; ++i) gc.c_sch_shift_tot += cu(37 + i);
  gc.rhs_41 = rhs_41;

  bool all_ok = true;
  i128 mx_v = 0;
  for (int mm = 0; mm < 41; ++mm) {
    if (!rhs_41[mm].has_value()) {
      all_ok = false;
      break;
    }
    if (mm == 0 || *rhs_41[mm] > mx_v) mx_v = *rhs_41[mm];
  }
  gc.mx = all_ok ? std::optional<i128>(mx_v) : std::nullopt;

  require_cond(gc.c_sch_lb >= 0 && gc.c_sch_ub >= 0 &&
                   (gc.c_sch_lb + gc.c_sch_ub <= gc.c_sch_rad_tot) &&
                   gc.c_sch_shift_tot >= 0 && gc.C2_u >= 0 && gc.lam_u >= 0,
               "checkGroupedCertMeta failed");
  return gc;
}

using Box5 = std::array<i128, 10>;

struct BoxAux {
  i128 e_bud_hi;
  i128 m2_lo;
  i128 m2_hi;
  i128 H_max;
  i128 W_max;
};

inline i128 sq_min_d(i128 l, i128 u) {
  if (u < 0) return ediv_pos(u * u, D_SCALE);
  if (l > 0) return ediv_pos(l * l, D_SCALE);
  return 0;
}

inline std::pair<i128, i128> mul_iv_d(i128 al, i128 ah, i128 bl, i128 bh) {
  i128 p1 = al * bl;
  i128 p2 = al * bh;
  i128 p3 = ah * bl;
  i128 p4 = ah * bh;
  i128 mn = std::min(std::min(p1, p2), std::min(p3, p4));
  i128 mx = std::max(std::max(p1, p2), std::max(p3, p4));
  return {ediv_pos(mn, D_SCALE), ediv_pos(mx + D_SCALE - 1, D_SCALE)};
}

inline i128 h_tan_d(const Box5& b, i128 u_m, i128 rho_m) {
  i128 om = D_SCALE - u_m * u_m;
  i128 s_end = (u_m >= 0) ? b[8] : b[9];
  i128 t_sig = ediv_pos(u_m * s_end, 1000);
  i128 dh_end = (rho_m >= 0) ? (b[6] - b[5]) : (b[7] - b[4]);
  i128 t_dh = ediv_pos(2 * rho_m * om * dh_end, 1000000000LL);
  i128 t_e = ediv_pos(rho_m * rho_m * om * b[3] + D2_SCALE - 1, D2_SCALE);
  return t_sig + t_dh - t_e;
}

// Returns either (reason >= 0, nullopt) if infeasible, or (-1, BoxAux) if feasible.
inline std::pair<int, std::optional<BoxAux>> box_aux_d(const Box5& b, i128 a_i, i128 b_i) {
  i128 m = b[0];
  require_cond(m > D_SCALE, "box m_lo <= D_SCALE in box_aux_d");
  i128 m2 = m * m;
  i128 m3 = m2 * m;
  i128 m4 = m3 * m;
  i128 num = 5 * (m2 - D2_SCALE) * (5 * m2 + 32 * D_SCALE * m + 5 * D2_SCALE);
  i128 den = 6 * (m4 + 16 * D_SCALE * m3 + 36 * D2_SCALE * m2 + 16 * D3_SCALE * m + D4_SCALE);
  require_cond(num >= 0 && den > 0, "unexpected negative Pade num/den");

  U256 num_sq = u256_mul128(static_cast<u128>(num), static_cast<u128>(num));
  U256 d_num_sq = u256_mul_u64(num_sq, static_cast<uint64_t>(D_SCALE));
  U256 den_sq = u256_mul128(static_cast<u128>(den), static_cast<u128>(den));
  i128 pade_sq_lo = static_cast<i128>(u256_div_to_u128(d_num_sq, den_sq));

  i128 e_bud_hi = 2 * (307370 - pade_sq_lo);
  if (e_bud_hi < b[2] + sq_min_d(b[6], b[7])) return {0, std::nullopt};

  i128 m2_lo = ediv_pos(m2, D_SCALE);
  i128 m2_hi = ediv_pos(b[1] * b[1] + D_SCALE - 1, D_SCALE);
  i128 denom1 = m2_hi - D_SCALE;
  if (denom1 <= 0) return {1, std::nullopt};

  i128 ad = a_i * D_SCALE;
  i128 bd = b_i * D_SCALE;
  i128 h_max_a = denom1 - ediv_pos(m2_lo * sq_min_d(b[4] + ad, b[5] + ad), denom1);
  i128 h_max_b = denom1 - ediv_pos(m2_lo * sq_min_d(b[4] + bd, b[5] + bd), denom1);
  i128 h_max = std::min(h_max_a, h_max_b);
  if (h_max < 0) return {1, std::nullopt};

  i128 m4_lo = ediv_pos(m2_lo * m2_lo, D_SCALE);
  i128 m4_hi = ediv_pos(m2_hi * m2_hi + D_SCALE - 1, D_SCALE);
  i128 denom2 = m4_hi - D_SCALE;
  if (denom2 <= 0) return {2, std::nullopt};

  i128 ab_s = (a_i + b_i) * D_SCALE;
  i128 ab_d = (a_i - b_i) * D_SCALE;
  i128 u_lo = 2 * b[4] + ab_s + b[8];
  i128 u_hi = 2 * b[5] + ab_s + b[9];
  i128 w_max_p = denom2 - ediv_pos(m4_lo * sq_min_d(u_lo + ab_d, u_hi + ab_d), denom2);
  i128 w_max_m = denom2 - ediv_pos(m4_lo * sq_min_d(u_lo - ab_d, u_hi - ab_d), denom2);
  i128 w_max = std::min(w_max_p, w_max_m);
  if (w_max < 0) return {2, std::nullopt};

  i128 wk_lo = 2 * (b[4] - b[7]) + b[8];
  i128 wk_hi = 2 * (b[5] - b[6]) + b[9];
  if (4 * b[3] * w_max < sq_min_d(wk_lo, wk_hi) * D_SCALE) return {3, std::nullopt};

  return {-1, BoxAux{e_bud_hi, m2_lo, m2_hi, h_max, w_max}};
}

inline i128 eval_core_d(const GroupedCert& gc, i128 rhs_base, const Box5& b, const BoxAux& aux,
                        i128 h_lb, i128 tc, i128 ts) {
  i128 a_u = gc.a_i * D_SCALE;
  i128 b_u = gc.b_i * D_SCALE;
  i128 c_diff = gc.c_sch_lb - gc.c_sch_ub;
  i128 c1_h = gc.c_hka + gc.c_hkb;
  i128 n1_const = gc.c_invM1 * D_SCALE + a_u * gc.c_hka + b_u * gc.c_hkb;
  i128 n1_h_lo = n1_const + c1_h * ((c1_h >= 0) ? b[4] : b[5]);

  i128 al_p = b[4] + a_u + gc.ca0_u;
  i128 ah_p = b[5] + a_u + gc.ca0_u;
  i128 bl_p = b[4] + b_u + gc.cb0_u;
  i128 bh_p = b[5] + b_u + gc.cb0_u;

  i128 one_p_ca2_hi = D_SCALE + ediv_pos(gc.ca0_u * gc.ca0_u + D_SCALE - 1, D_SCALE);
  i128 one_p_cb2_hi = D_SCALE + ediv_pos(gc.cb0_u * gc.cb0_u + D_SCALE - 1, D_SCALE);
  i128 d1_sq_hi = std::max<i128>(
      0, ediv_pos(one_p_ca2_hi * aux.m2_hi + D_SCALE - 1, D_SCALE) - D_SCALE - h_lb - sq_min_d(al_p, ah_p));
  i128 d2_sq_hi = std::max<i128>(
      0, ediv_pos(one_p_cb2_hi * aux.m2_hi + D_SCALE - 1, D_SCALE) - D_SCALE - h_lb - sq_min_d(bl_p, bh_p));

  i128 err_cross = ediv_pos(ediv_pos(tc * d1_sq_hi + 999, 1000) + ediv_pos(1000 * d2_sq_hi + tc - 1, tc) + 1, 2);
  i128 err_sh = ediv_pos(ediv_pos(ts * d1_sq_hi + 999, 1000) + ediv_pos(1000 * D_SCALE + ts - 1, ts) + 1, 2);
  i128 num1_lo = n1_h_lo - gc.c_sch_shift_tot * err_sh;

  auto [ab_prod_lo, ab_prod_hi] = mul_iv_d(al_p, ah_p, bl_p, bh_p);
  i128 h_ph = (gc.c_Phik >= 0) ? b[4] : b[5];
  i128 s_ph = (gc.c_Phik >= 0) ? b[8] : b[9];
  i128 phik_num_lo = gc.c_Phik * (2 * h_ph + (gc.a_i + gc.b_i) * D_SCALE + s_ph);
  i128 ab_end = (c_diff >= 0) ? ab_prod_lo : ab_prod_hi;
  i128 cen_num_lo = c_diff * (D_SCALE + h_lb + ab_end);
  i128 num2_lo = gc.c_invM2 * D_SCALE + phik_num_lo + cen_num_lo - gc.c_sch_rad_tot * err_cross;

  i128 inv1_lo = ediv_pos(D2_SCALE, b[1]);
  i128 inv1_hi = ediv_pos(D2_SCALE + b[0] - 1, b[0]);
  i128 inv2_lo = ediv_pos(inv1_lo * inv1_lo, D_SCALE);
  i128 inv2_hi = ediv_pos(inv1_hi * inv1_hi + D_SCALE - 1, D_SCALE);
  i128 inv3_lo = ediv_pos(inv2_lo * inv1_lo, D_SCALE);
  i128 inv3_hi = ediv_pos(inv2_hi * inv1_hi + D_SCALE - 1, D_SCALE);
  i128 inv4_lo = ediv_pos(inv3_lo * inv1_lo, D_SCALE);
  i128 inv4_hi = ediv_pos(inv3_hi * inv1_hi + D_SCALE - 1, D_SCALE);
  i128 inv5_lo = ediv_pos(inv4_lo * inv1_lo, D_SCALE);
  i128 inv5_hi = ediv_pos(inv4_hi * inv1_hi + D_SCALE - 1, D_SCALE);
  i128 inv6_lo = ediv_pos(inv5_lo * inv1_lo, D_SCALE);
  i128 inv6_hi = ediv_pos(inv5_hi * inv1_hi + D_SCALE - 1, D_SCALE);

  i128 lhs1 = ediv_pos(num1_lo * ((num1_lo >= 0) ? inv1_lo : inv1_hi), D_SCALE);
  i128 lhs2 = ediv_pos(num2_lo * ((num2_lo >= 0) ? inv2_lo : inv2_hi), D_SCALE);
  i128 lhs3 = gc.c_invM3 * ((gc.c_invM3 >= 0) ? inv3_lo : inv3_hi);
  i128 lhs4 = gc.c_invM4 * ((gc.c_invM4 >= 0) ? inv4_lo : inv4_hi);
  i128 lhs6 = gc.c_invM6 * ((gc.c_invM6 >= 0) ? inv6_lo : inv6_hi);
  i128 lhs_d2 = lhs1 + lhs2 + lhs3 + lhs4 + lhs6;

  i128 pk0_sq_hi = ediv_pos(gc.pk0_u * gc.pk0_u + D_SCALE - 1, D_SCALE);
  i128 p_end = (gc.pk0_u >= 0) ? b[6] : b[7];
  i128 neg2_pk_psi_hi = ediv_pos(-2 * gc.pk0_u * p_end + D_SCALE - 1, D_SCALE);
  i128 var_d2_hi = 2 * (gc.C2_u + gc.lam_u) * (aux.e_bud_hi + pk0_sq_hi + neg2_pk_psi_hi) -
                   2 * gc.lam_u * b[2];
  return lhs_d2 - (rhs_base + var_d2_hi);
}

// Strict minimal JSON parser for `sos_certs.json` (supports integers up to 128-bit, booleans, strings, arrays, objects).
struct JsonReader {
  const std::string& s;
  size_t i = 0;

  void ws() {
    while (i < s.size() && std::isspace(static_cast<unsigned char>(s[i]))) ++i;
  }

  void expect(char c) {
    ws();
    if (i >= s.size() || s[i] != c) fail(std::string("JSON expected '") + c + "'");
    ++i;
  }

  bool try_consume(char c) {
    ws();
    if (i < s.size() && s[i] == c) {
      ++i;
      return true;
    }
    return false;
  }

  std::string read_str() {
    expect('"');
    std::string out;
    while (i < s.size() && s[i] != '"') {
      if (s[i] == '\\') {
        ++i;
        require_cond(i < s.size(), "unterminated JSON escape");
      }
      out.push_back(s[i++]);
    }
    expect('"');
    return out;
  }

  bool read_bool() {
    ws();
    if (s.compare(i, 4, "true") == 0) {
      i += 4;
      return true;
    }
    if (s.compare(i, 5, "false") == 0) {
      i += 5;
      return false;
    }
    fail("JSON expected boolean");
  }

  i128 read_i128() {
    ws();
    require_cond(i < s.size(), "JSON expected integer");
    bool neg = false;
    if (s[i] == '-') {
      neg = true;
      ++i;
    }
    require_cond(i < s.size() && std::isdigit(static_cast<unsigned char>(s[i])), "JSON invalid integer");
    u128 v = 0;
    while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i]))) {
      v = v * 10 + static_cast<unsigned>(s[i] - '0');
      ++i;
    }
    return neg ? -static_cast<i128>(v) : static_cast<i128>(v);
  }

  std::vector<i128> read_i128_vec() {
    expect('[');
    std::vector<i128> out;
    if (try_consume(']')) return out;
    while (true) {
      out.push_back(read_i128());
      if (try_consume(']')) break;
      expect(',');
    }
    return out;
  }

  std::vector<std::array<i128, 4>> read_terms4() {
    expect('[');
    std::vector<std::array<i128, 4>> out;
    if (try_consume(']')) return out;
    while (true) {
      auto v = read_i128_vec();
      require_cond(v.size() == 4, "term tuple length != 4");
      out.push_back({v[0], v[1], v[2], v[3]});
      if (try_consume(']')) break;
      expect(',');
    }
    return out;
  }

  std::vector<std::vector<int64_t>> read_cols() {
    expect('[');
    std::vector<std::vector<int64_t>> out;
    if (try_consume(']')) return out;
    while (true) {
      expect('[');
      std::vector<int64_t> col;
      if (!try_consume(']')) {
        while (true) {
          i128 x = read_i128();
          require_cond(x >= -2147483648LL && x < 2147483648LL, "SOS column entry out of int32 range");
          col.push_back(static_cast<int64_t>(x));
          if (try_consume(']')) break;
          expect(',');
        }
      }
      out.push_back(std::move(col));
      if (try_consume(']')) break;
      expect(',');
    }
    return out;
  }

  FullCertInput read_cert() {
    expect('{');
    FullCertInput fc;
    if (try_consume('}')) fail("empty cert object");
    while (true) {
      std::string k = read_str();
      expect(':');
      if (k == "is1d") fc.is1d = read_bool();
      else if (k == "mode_m") fc.mode_m = static_cast<int>(read_i128());
      else if (k == "mw_th") fc.mw_th = static_cast<int>(read_i128());
      else if (k == "mp_th") fc.mp_th = static_cast<int>(read_i128());
      else if (k == "a_i") fc.a_i = read_i128();
      else if (k == "b_i") fc.b_i = read_i128();
      else if (k == "pk0_m") fc.pk0_m = read_i128();
      else if (k == "ca0_m") fc.ca0_m = read_i128();
      else if (k == "cb0_m") fc.cb0_m = read_i128();
      else if (k == "cn_k") fc.cn_k = read_i128_vec();
      else if (k == "gc_k") fc.gc_k = read_i128_vec();
      else if (k == "C2_k") fc.C2_k = read_i128();
      else if (k == "lam_k") fc.lam_k = read_i128();
      else if (k == "K_U") fc.K_U = static_cast<int>(read_i128());
      else if (k == "cloc_d") fc.cloc_d = read_i128();
      else if (k == "w0_s2") fc.w0_s2 = read_i128();
      else if (k == "w_terms") fc.w_terms = read_terms4();
      else if (k == "p0_s2") fc.p0_s2 = read_i128();
      else if (k == "p_terms") fc.p_terms = read_terms4();
      else if (k == "cols_A") fc.cols_A = read_cols();
      else if (k == "cols_B") fc.cols_B = read_cols();
      else fail("unknown key in FullCertInput: " + k);
      if (try_consume('}')) break;
      expect(',');
    }
    return fc;
  }

  std::vector<FullCertInput> read_cert_list() {
    expect('[');
    std::vector<FullCertInput> out;
    if (try_consume(']')) return out;
    while (true) {
      out.push_back(read_cert());
      if (try_consume(']')) break;
      expect(',');
    }
    return out;
  }
};

struct BranchCounts {
  int64_t splits = 0;
  int64_t infeasible = 0;
  int64_t tan = 0;
  int64_t uniform = 0;
  int64_t multi = 0;
};

BranchCounts verify_branch_stream(const std::vector<std::string>& lines, size_t start_pos,
                                  const std::string& tag, i128 exp_a_i, i128 exp_b_i,
                                  const Box5& exp_root, const std::vector<GroupedCert>& gcerts,
                                  bool tamper_split_gap) {
  require_cond(start_pos < lines.size(), "missing BRANCH header");
  std::istringstream hss(lines[start_pos]);
  std::string kw, btag;
  int64_t ai64 = 0, bi64 = 0;
  Box5 root{};
  require_cond(static_cast<bool>(hss >> kw >> btag >> ai64 >> bi64), "malformed BRANCH header");
  require_cond(kw == "BRANCH" && btag == tag, "BRANCH tag mismatch");
  for (int k = 0; k < 10; ++k) {
    int64_t v = 0;
    require_cond(static_cast<bool>(hss >> v), "missing root coordinate");
    root[k] = v;
  }
  require_cond(ai64 == exp_a_i && bi64 == exp_b_i, "branch (a_i, b_i) mismatch");
  for (int c = 0; c < 5; ++c) {
    require_cond(root[2 * c] <= exp_root[2 * c] && root[2 * c + 1] >= exp_root[2 * c + 1],
                 "branch root box fails to cover required domain");
  }
  require_cond(root[0] > D_SCALE && root[2] >= 0, "branch root violates m_lo > D or e_lo >= 0");
  require_cond(gcerts.size() <= 1024, "branch exceeds 1024 certificate limit");

  BranchCounts cnt;
  size_t idx = start_pos + 1;
  std::vector<Box5> stk;
  stk.push_back(root);

  while (!stk.empty()) {
    Box5 b = stk.back();
    stk.pop_back();
    require_cond(idx < lines.size(), "premature EOF in branch " + tag);
    const std::string& ln = lines[idx++];
    std::istringstream ls(ln);
    char op = 0;
    require_cond(static_cast<bool>(ls >> op), "empty node line");
    if (op == 'S') {
      int coord = -1;
      int64_t mid_i = 0;
      require_cond(static_cast<bool>(ls >> coord >> mid_i), "malformed S line");
      i128 mid_l = mid_i;
      i128 mid_r = mid_l + ((tamper_split_gap && cnt.splits == 0) ? 1 : 0);
      require_cond(coord >= 0 && coord < 5 && mid_l >= -16777216 && mid_l < 16777216,
                   "split coord/mid out of range");
      i128 lo_c = b[2 * coord];
      i128 hi_c = b[2 * coord + 1];
      require_cond(lo_c <= mid_l && mid_l <= hi_c && mid_l == mid_r, "non-contiguous or invalid split");
      Box5 bl = b;
      bl[2 * coord + 1] = mid_l;
      Box5 br = b;
      br[2 * coord] = mid_r;
      cnt.splits++;
      stk.push_back(br);
      stk.push_back(bl);
    } else if (op == 'I') {
      int reason = -1;
      require_cond(static_cast<bool>(ls >> reason), "malformed I line");
      require_cond(reason >= 0 && reason < 16, "infeasible reason out of range");
      auto [r_act, _] = box_aux_d(b, exp_a_i, exp_b_i);
      require_cond(r_act == reason, "infeasible leaf check failed");
      cnt.infeasible++;
    } else if (op == 'T') {
      int64_t um = 0, rm = 0;
      require_cond(static_cast<bool>(ls >> um >> rm), "malformed T line");
      require_cond(std::abs(um) <= 1000 && rm >= -8388608 && rm < 8388608, "T params out of range");
      auto [r_act, aux] = box_aux_d(b, exp_a_i, exp_b_i);
      require_cond(r_act < 0 && aux.has_value(), "T leaf infeasible in box_aux_d");
      require_cond(h_tan_d(b, um, rm) > aux->H_max, "T leaf tangent inequality failed");
      cnt.tan++;
    } else if (op == 'U') {
      int64_t um = 0, rm = 0, c_idx = -1, tc = 0, ts = 0;
      require_cond(static_cast<bool>(ls >> um >> rm >> c_idx >> tc >> ts), "malformed U line");
      require_cond(std::abs(um) <= 1000 && rm >= -8388608 && rm < 8388608, "U tan params out of range");
      require_cond(c_idx >= 0 && static_cast<size_t>(c_idx) < gcerts.size() &&
                       tc > 0 && tc < 1048576 && ts > 0 && ts < 1048576,
                   "U cert/tau out of range");
      const auto& gc = gcerts[static_cast<size_t>(c_idx)];
      require_cond(gc.mx.has_value(), "U leaf references non-universal 1D cert");
      auto [r_act, aux] = box_aux_d(b, exp_a_i, exp_b_i);
      require_cond(r_act < 0 && aux.has_value(), "U leaf infeasible in box_aux_d");
      i128 h_lb = std::max<i128>(0, h_tan_d(b, um, rm));
      require_cond(eval_core_d(gc, *gc.mx, b, *aux, h_lb, tc, ts) > 0, "U leaf margin <= 0");
      cnt.uniform++;
    } else if (op == 'M') {
      int64_t um = 0, rm = 0;
      require_cond(static_cast<bool>(ls >> um >> rm), "malformed M line");
      require_cond(std::abs(um) <= 1000 && rm >= -8388608 && rm < 8388608, "M tan params out of range");
      auto [r_act, aux] = box_aux_d(b, exp_a_i, exp_b_i);
      require_cond(r_act < 0 && aux.has_value(), "M leaf infeasible in box_aux_d");
      i128 h_lb = std::max<i128>(0, h_tan_d(b, um, rm));
      for (int m_i = 0; m_i < 41; ++m_i) {
        int64_t c_idx = -1, tc = 0, ts = 0;
        require_cond(static_cast<bool>(ls >> c_idx >> tc >> ts), "truncated M line");
        require_cond(c_idx >= 0 && static_cast<size_t>(c_idx) < gcerts.size() &&
                         tc > 0 && tc < 1048576 && ts > 0 && ts < 1048576,
                     "M cert/tau out of range");
        const auto& gc = gcerts[static_cast<size_t>(c_idx)];
        require_cond(gc.rhs_41[m_i].has_value(), "M leaf mode missing rhs");
        require_cond(eval_core_d(gc, *gc.rhs_41[m_i], b, *aux, h_lb, tc, ts) > 0,
                     "M leaf mode margin <= 0");
      }
      cnt.multi++;
    } else {
      fail(std::string("unknown node op: ") + op);
    }
  }
  require_cond(idx < lines.size() && lines[idx] == ("END_BRANCH " + tag), "missing END_BRANCH " + tag);
  return cnt;
}

}  // namespace

int main(int argc, char** argv) {
  // Self-test Euclidean floor division on negative integers at startup:
  require_cond(ediv_pos(-7, 3) == -3 && ediv_pos(-6, 3) == -2 && ediv_pos(7, 3) == 2,
               "ediv_pos self-test failed");

  if (argc < 3) {
    fail("usage: verify_exact <sos_certs.json> <kdtree_witness.txt> [options]");
  }
  std::string sos_path = argv[1];
  std::string kdt_path = argv[2];
  std::string branch = "all";
  std::optional<int64_t> tamper_root_mlo;
  std::string tamper_drop_branch;
  std::optional<int64_t> tamper_sos_w0;
  std::optional<int64_t> tamper_rhs_delta;
  bool tamper_split_gap = false;

  for (int a = 3; a < argc; ++a) {
    std::string arg = argv[a];
    if (arg == "--branch" && a + 1 < argc) branch = argv[++a];
    else if (arg == "--tamper-root-mlo" && a + 1 < argc) tamper_root_mlo = std::stoll(argv[++a]);
    else if (arg == "--tamper-drop-branch" && a + 1 < argc) tamper_drop_branch = argv[++a];
    else if (arg == "--tamper-sos-w0" && a + 1 < argc) tamper_sos_w0 = std::stoll(argv[++a]);
    else if (arg == "--tamper-rhs-delta" && a + 1 < argc) tamper_rhs_delta = std::stoll(argv[++a]);
    else if (arg == "--tamper-split-gap") tamper_split_gap = true;
    else fail("unknown CLI flag: " + arg);
  }

  std::string jtxt = read_text_or_gz(sos_path);
  JsonReader jr{jtxt, 0};
  jr.expect('{');
  std::string schema;
  std::vector<FullCertInput> raw_a2, raw_b;
  while (true) {
    std::string k = jr.read_str();
    jr.expect(':');
    if (k == "schema") schema = jr.read_str();
    else if (k == "A2") raw_a2 = jr.read_cert_list();
    else if (k == "B") raw_b = jr.read_cert_list();
    else fail("unknown top-level JSON key: " + k);
    if (jr.try_consume('}')) break;
    jr.expect(',');
  }
  require_cond(schema == "higher-mahler-subgolden-sos-v1", "unexpected sos_certs.json schema");

  if (tamper_drop_branch == "A2") raw_a2.clear();
  if (tamper_drop_branch == "B") raw_b.clear();
  if (tamper_sos_w0.has_value() && !raw_a2.empty()) {
    raw_a2[0].w0_s2 -= static_cast<i128>(*tamper_sos_w0);
  }

  std::string ktxt = read_text_or_gz(kdt_path);
  std::istringstream kf(ktxt);
  std::vector<std::string> lines;
  std::string line;
  while (std::getline(kf, line)) {
    while (!line.empty() && std::isspace(static_cast<unsigned char>(line.back()))) line.pop_back();
    size_t st = 0;
    while (st < line.size() && std::isspace(static_cast<unsigned char>(line[st]))) ++st;
    if (st < line.size()) lines.push_back(line.substr(st));
  }
  require_cond(!lines.empty() && lines[0] == "HEADER higher-mahler-subgolden-kdtree-v1",
               "missing kdtree_witness header");

  if (tamper_root_mlo.has_value()) {
    for (auto& ln : lines) {
      if (ln.rfind("BRANCH A2 ", 0) == 0 || ln.rfind("BRANCH B ", 0) == 0) {
        std::istringstream iss(ln);
        std::vector<std::string> ps;
        std::string w;
        while (iss >> w) ps.push_back(w);
        if (ps.size() == 14) {
          ps[4] = std::to_string(*tamper_root_mlo);
          std::ostringstream oss;
          for (size_t q = 0; q < ps.size(); ++q) {
            if (q) oss << ' ';
            oss << ps[q];
          }
          ln = oss.str();
        }
        break;
      }
    }
  }

  constexpr Box5 ROOT_A2 = {1187500, 1618035, 0, 614740, -2100000, 100000,
                            -1000000, 1000000, -1618100, 1618100};
  constexpr Box5 ROOT_B = {1280776, 1618035, 0, 614740, -2100000, 100000,
                           -1000000, 1000000, -1618100, 1618100};

  std::vector<GroupedCert> gcerts_a2, gcerts_b;
  if (branch == "all" || branch == "A2") {
    require_cond(!raw_a2.empty(), "empty A2 SOS certificate list");
    for (const auto& fc : raw_a2) gcerts_a2.push_back(compile_full_cert(fc, 1, 1));
    if (tamper_rhs_delta.has_value()) {
      for (auto& gc : gcerts_a2) {
        for (auto& r : gc.rhs_41) {
          if (r.has_value()) *r += *tamper_rhs_delta;
        }
        if (gc.mx.has_value()) *gc.mx += *tamper_rhs_delta;
      }
    }
  }
  if (branch == "all" || branch == "B") {
    require_cond(!raw_b.empty(), "empty B SOS certificate list");
    for (const auto& fc : raw_b) gcerts_b.push_back(compile_full_cert(fc, 1, 0));
    if (tamper_rhs_delta.has_value()) {
      for (auto& gc : gcerts_b) {
        for (auto& r : gc.rhs_41) {
          if (r.has_value()) *r += *tamper_rhs_delta;
        }
        if (gc.mx.has_value()) *gc.mx += *tamper_rhs_delta;
      }
    }
  }

  size_t idx_a2 = lines.size(), idx_b = lines.size();
  for (size_t q = 1; q < lines.size(); ++q) {
    if (lines[q].rfind("BRANCH A2 ", 0) == 0 && idx_a2 == lines.size()) idx_a2 = q;
    if (lines[q].rfind("BRANCH B ", 0) == 0 && idx_b == lines.size()) idx_b = q;
  }

  BranchCounts cnt_a2{}, cnt_b{};
  if (branch == "all" || branch == "A2") {
    require_cond(idx_a2 < lines.size(), "BRANCH A2 block not found");
    cnt_a2 = verify_branch_stream(lines, idx_a2, "A2", 1, 1, ROOT_A2, gcerts_a2, tamper_split_gap);
  }
  if (branch == "all" || branch == "B") {
    require_cond(idx_b < lines.size(), "BRANCH B block not found");
    cnt_b = verify_branch_stream(lines, idx_b, "B", 1, 0, ROOT_B, gcerts_b, tamper_split_gap);
  }

  std::cout << "CPP_EXACT_INT_CERTIFIED: SubgoldenFourTermCoverHolds branch=" << branch
            << " A2_certs=" << gcerts_a2.size() << " A2_splits=" << cnt_a2.splits
            << " B_certs=" << gcerts_b.size() << " B_splits=" << cnt_b.splits << "\n";
  return 0;
}
