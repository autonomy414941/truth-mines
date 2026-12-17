// Rigorous IEEE-754 FE_UPWARD outward-rounded interval verifier for
// BoundedCubicResolventCoverHolds (C(3) = 27/4 = 6.75).
//
// Uses ONLY IEEE-754 hardware +, -, *, /, and std::sqrt under FE_UPWARD
// (zero libm transcendental calls: no exp, log, pow, sin, cos, or hypot).

#include <algorithm>
#include <array>
#include <atomic>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>


namespace {

// Prevent algebraic sign-folding across directed-rounding operations at -O3.
inline double opaque(double x) noexcept {
#if defined(__x86_64__)
  asm volatile("" : "+x"(x));
#elif defined(__aarch64__)
  asm volatile("" : "+w"(x));
#else
  volatile double v = x;
  x = v;
#endif
  return x;
}

// Under FE_UPWARD:
inline double up_add(double a, double b) noexcept { return opaque(a) + opaque(b); }
inline double up_sub(double a, double b) noexcept { return opaque(a) - opaque(b); }
inline double dn_add(double a, double b) noexcept { return -((-opaque(a)) + (-opaque(b))); }
inline double dn_sub(double a, double b) noexcept { return -((opaque(b)) - (opaque(a))); }

inline double up_mul_nn(double a, double b) noexcept { return opaque(a) * opaque(b); }
inline double dn_mul_nn(double a, double b) noexcept { return -((-opaque(a)) * opaque(b)); }

inline double up_div_pos(double a, double b) noexcept {
  // Valid for any sign of a and b > 0 under FE_UPWARD!
  return opaque(a) / opaque(b);
}
inline double dn_div_pos(double a, double b) noexcept {
  return -((-opaque(a)) / opaque(b));
}

inline double up_sqrt(double a) noexcept {
  return (a <= 0.0) ? 0.0 : std::sqrt(opaque(a));
}
inline double dn_sqrt(double a) noexcept {
  if (a <= 0.0) return 0.0;
  // Let s = up_sqrt(a) >= sqrt(a). If s == 0, return 0.
  // Note dn_div_pos(a, s) <= a / s <= a / sqrt(a) = sqrt(a)!
  double s = up_sqrt(a);
  return (s <= 0.0) ? 0.0 : std::min(s, dn_div_pos(a, s));
}

struct Iv {
  double lo;
  double hi;

  constexpr Iv() noexcept : lo(0.0), hi(0.0) {}
  constexpr Iv(double v) noexcept : lo(v), hi(v) {}
  constexpr Iv(double l, double h) noexcept : lo(l), hi(h) {}

  static Iv pt(double v) noexcept { return Iv(v, v); }
};

inline Iv operator+(Iv a, Iv b) noexcept {
  return Iv(dn_add(a.lo, b.lo), up_add(a.hi, b.hi));
}
inline Iv operator-(Iv a, Iv b) noexcept {
  return Iv(dn_sub(a.lo, b.hi), up_sub(a.hi, b.lo));
}
inline Iv operator-(Iv a) noexcept {
  return Iv(-a.hi, -a.lo);
}
inline Iv operator*(Iv a, Iv b) noexcept {
  double oa_lo = opaque(a.lo), oa_hi = opaque(a.hi);
  double ob_lo = opaque(b.lo), ob_hi = opaque(b.hi);
  double u1 = oa_lo * ob_lo, u2 = oa_lo * ob_hi, u3 = oa_hi * ob_lo, u4 = oa_hi * ob_hi;
  double d1 = -((-oa_lo) * ob_lo), d2 = -((-oa_lo) * ob_hi);
  double d3 = -((-oa_hi) * ob_lo), d4 = -((-oa_hi) * ob_hi);
  return Iv(std::min({d1, d2, d3, d4}), std::max({u1, u2, u3, u4}));
}
inline Iv operator/(Iv a, Iv b) noexcept {
  // Requires b.lo > 0.
  double lo_num = (a.lo >= 0.0) ? dn_div_pos(a.lo, b.hi) : dn_div_pos(a.lo, b.lo);
  double hi_num = (a.hi >= 0.0) ? up_div_pos(a.hi, b.lo) : up_div_pos(a.hi, b.hi);
  return Iv(lo_num, hi_num);
}
inline Iv iv_abs(Iv a) noexcept {
  if (a.lo >= 0.0) return a;
  if (a.hi <= 0.0) return Iv(-a.hi, -a.lo);
  return Iv(0.0, std::max(-a.lo, a.hi));
}
inline Iv iv_sqr(Iv a) noexcept {
  Iv aa = iv_abs(a);
  return Iv(dn_mul_nn(aa.lo, aa.lo), up_mul_nn(aa.hi, aa.hi));
}
inline Iv iv_sqrt(Iv a) noexcept {
  return Iv(dn_sqrt(std::max(0.0, a.lo)), up_sqrt(std::max(0.0, a.hi)));
}
inline Iv iv_hypot(Iv a, Iv b) noexcept {
  return iv_sqrt(iv_sqr(a) + iv_sqr(b));
}
inline double up_hypot(double a, double b) noexcept {
  double aa = std::abs(a), bb = std::abs(b);
  return up_sqrt(up_add(up_mul_nn(aa, aa), up_mul_nn(bb, bb)));
}
inline double dn_hypot(double a, double b) noexcept {
  double aa = std::abs(a), bb = std::abs(b);
  return dn_sqrt(dn_add(dn_mul_nn(aa, aa), dn_mul_nn(bb, bb)));
}
inline double dn_abs_diff(double a, double b) noexcept {
  return (a >= b) ? dn_sub(a, b) : dn_sub(b, a);
}

inline double up_pow_uint(double base_hi, int exp) noexcept {
  // base_hi >= 0, exp >= 0
  double res = 1.0;
  double cur = base_hi;
  int e = exp;
  while (e > 0) {
    if (e & 1) res = up_mul_nn(res, cur);
    e >>= 1;
    if (e > 0) cur = up_mul_nn(cur, cur);
  }
  return res;
}

struct CIv {
  Iv re;
  Iv im;

  constexpr CIv() noexcept : re(0.0), im(0.0) {}
  constexpr CIv(Iv r, Iv i) noexcept : re(r), im(i) {}
  static CIv pt(double r, double i = 0.0) noexcept { return CIv(Iv(r, r), Iv(i, i)); }
};

inline CIv operator+(CIv a, CIv b) noexcept { return CIv(a.re + b.re, a.im + b.im); }
inline CIv operator-(CIv a, CIv b) noexcept { return CIv(a.re - b.re, a.im - b.im); }
inline CIv operator*(CIv a, CIv b) noexcept {
  return CIv(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re);
}
inline CIv operator*(CIv a, Iv s) noexcept { return CIv(a.re * s, a.im * s); }
inline CIv operator/(CIv a, CIv b) noexcept {
  Iv den = iv_sqr(b.re) + iv_sqr(b.im);
  return CIv((a.re * b.re + a.im * b.im) / den, (a.im * b.re - a.re * b.im) / den);
}
inline Iv civ_abs(CIv z) noexcept { return iv_hypot(z.re, z.im); }
inline double civ_abs_hi(CIv z) noexcept { return civ_abs(z).hi; }
inline double civ_abs_lo(CIv z) noexcept { return civ_abs(z).lo; }

inline CIv civ_pow_uint(CIv base, int exp) noexcept {
  CIv res = CIv::pt(1.0, 0.0);
  CIv cur = base;
  int e = exp;
  while (e > 0) {
    if (e & 1) res = res * cur;
    e >>= 1;
    if (e > 0) cur = cur * cur;
  }
  return res;
}

// Pure rational upper bounds on exp(-v) for v >= 0:
// exp_hi3(v) = 1 / (1 + v + v^2/2 + v^3/6) >= exp(-v).
inline double exp_hi3(double v_lo) noexcept {
  if (v_lo <= 0.0) return 1.0;
  double v2 = dn_mul_nn(v_lo, v_lo);
  double v3 = dn_mul_nn(v2, v_lo);
  double den = dn_add(1.0, dn_add(v_lo, dn_add(dn_mul_nn(0.5, v2), dn_div_pos(v3, 6.0))));
  return up_div_pos(1.0, den);
}

// exp_hi16(v) = (exp_hi3(v / 16))^16 >= (exp(-v / 16))^16 = exp(-v).
inline double exp_hi16(double v_lo) noexcept {
  if (v_lo <= 0.0) return 1.0;
  double x = dn_mul_nn(v_lo, 0.0625); // 0.0625 = 1/16 exact in binary64
  double r = exp_hi3(x);
  double r2 = up_mul_nn(r, r);
  double r4 = up_mul_nn(r2, r2);
  double r8 = up_mul_nn(r4, r4);
  return up_mul_nn(r8, r8);
}

// Rigorous upper bound on (1 - v/k)^(k - m) for v >= v_lo >= 0, k in [k_lo, k_hi] (k_hi < 0 => inf).
inline double dec_band_hi(double v_lo, int k_lo, int k_hi, int m) noexcept {
  if (v_lo <= 0.0 || k_lo <= m) return 1.0;
  double alpha = dn_div_pos(static_cast<double>(k_lo - m), static_cast<double>(k_lo));
  double b = exp_hi16(dn_mul_nn(alpha, v_lo));
  if (m == 0 && k_hi > 0 && v_lo < static_cast<double>(k_hi)) {
    double base_hi = up_sub(1.0, dn_div_pos(v_lo, static_cast<double>(k_hi)));
    if (base_hi <= 0.0) return 0.0;
    b = std::min(b, up_pow_uint(base_hi, k_hi));
  }
  return b;
}

// Rigorous upper bound on (k / (k + u))^k for k >= k_lo, u >= u0 >= 0.
inline double ya_band_hi(int k_lo, double u0) noexcept {
  if (u0 <= 0.0) return 1.0;
  double kl = static_cast<double>(k_lo);
  double base_hi = up_div_pos(kl, dn_add(kl, u0));
  return up_pow_uint(base_hi, k_lo);
}

// Outward-rounded interval enclosure of n! for 0 <= n <= 20 (exact in double for n <= 18, outward Iv for 19!, 20!).
// Plain double thresholds used later for adaptive box subdivision / candidate selection only choose splits or
// probe coordinates; every box acceptance check runs exclusively through outward-rounded primitives.
Iv fact_iv(int n) noexcept {
  Iv r(1.0, 1.0);
  for (int i = 2; i <= n; ++i) r = r * Iv(static_cast<double>(i));
  return r;
}

[[noreturn]] void fail(const std::string& msg) {
  std::cerr << "VERIFICATION FAILED: " << msg << "\n";
  std::exit(1);
}

void verify_ieee754_rounding() {
  if (std::fesetround(FE_UPWARD) != 0) {
    fail("std::fesetround(FE_UPWARD) failed");
  }
  double lo13 = dn_div_pos(1.0, 3.0);
  double hi13 = up_div_pos(1.0, 3.0);
  if (!(lo13 < hi13)) {
    fail("directed rounding self-test failed on 1/3");
  }
  double lo_eps = dn_add(1.0, 1e-17);
  double hi_eps = up_add(1.0, 1e-17);
  if (!(lo_eps == 1.0 && hi_eps > 1.0)) {
    fail("directed rounding self-test failed on 1 + 1e-17");
  }
}

// ---------------------------------------------------------------------------
// Minimal JSON parser for grid.json
// ---------------------------------------------------------------------------

struct GridData {
  std::string schema;
  int64_t target_num = 0, target_den = 0;
  int64_t u_denom = 0, u_max_num = 0;
  int64_t d0_num = 0, d0_den = 0;
  int64_t s0_num = 0, s0_den = 0;
  int64_t vc_num = 0, vc_den = 0;
  int64_t vcap_num = 0, vcap_den = 0;
  std::vector<std::pair<int64_t, int64_t>> u_bands;
  std::vector<std::pair<int, int>> exterior_k_bands;
  std::vector<std::pair<int, int>> compact_k_bands;
};

void skip_ws(const std::string& s, size_t& pos) {
  while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\n' || s[pos] == '\r' || s[pos] == '\t')) {
    ++pos;
  }
}

int64_t parse_int64_field(const std::string& s, const std::string& key) {
  std::string pat = "\"" + key + "\"";
  size_t p = s.find(pat);
  if (p == std::string::npos) fail("missing key " + key + " in grid.json");
  p = s.find(':', p + pat.size());
  if (p == std::string::npos) fail("malformed key " + key + " in grid.json");
  ++p;
  skip_ws(s, p);
  size_t end = p;
  if (end < s.size() && s[end] == '-') ++end;
  while (end < s.size() && std::isdigit(static_cast<unsigned char>(s[end]))) ++end;
  if (end == p) fail("expected integer for key " + key);
  return std::stoll(s.substr(p, end - p));
}

std::string parse_string_field(const std::string& s, const std::string& key) {
  std::string pat = "\"" + key + "\"";
  size_t p = s.find(pat);
  if (p == std::string::npos) fail("missing key " + key + " in grid.json");
  p = s.find(':', p + pat.size());
  if (p == std::string::npos) fail("malformed key " + key);
  p = s.find('"', p + 1);
  if (p == std::string::npos) fail("expected string for key " + key);
  size_t end = s.find('"', p + 1);
  if (end == std::string::npos) fail("unterminated string for key " + key);
  return s.substr(p + 1, end - p - 1);
}

std::vector<std::pair<int64_t, int64_t>> parse_pair_array(const std::string& s, const std::string& key) {
  std::string pat = "\"" + key + "\"";
  size_t p = s.find(pat);
  if (p == std::string::npos) fail("missing array " + key + " in grid.json");
  p = s.find('[', p + pat.size());
  if (p == std::string::npos) fail("expected '[' for " + key);
  ++p;
  std::vector<std::pair<int64_t, int64_t>> out;
  while (true) {
    skip_ws(s, p);
    if (p >= s.size()) fail("unterminated array " + key);
    if (s[p] == ']') break;
    if (s[p] == ',') { ++p; continue; }
    if (s[p] != '[') fail("expected inner '[' in " + key);
    ++p;
    skip_ws(s, p);
    size_t e1 = p;
    if (e1 < s.size() && s[e1] == '-') ++e1;
    while (e1 < s.size() && std::isdigit(static_cast<unsigned char>(s[e1]))) ++e1;
    int64_t a = std::stoll(s.substr(p, e1 - p));
    p = s.find(',', e1);
    if (p == std::string::npos) fail("expected ',' in pair in " + key);
    ++p;
    skip_ws(s, p);
    size_t e2 = p;
    if (e2 < s.size() && s[e2] == '-') ++e2;
    while (e2 < s.size() && std::isdigit(static_cast<unsigned char>(s[e2]))) ++e2;
    int64_t b = std::stoll(s.substr(p, e2 - p));
    p = s.find(']', e2);
    if (p == std::string::npos) fail("expected ']' in pair in " + key);
    ++p;
    out.emplace_back(a, b);
  }
  return out;
}

GridData load_grid(const std::string& path) {
  std::ifstream ifs(path);
  if (!ifs) fail("cannot open grid file: " + path);
  std::ostringstream oss;
  oss << ifs.rdbuf();
  std::string content = oss.str();

  GridData g;
  g.schema = parse_string_field(content, "schema");
  g.target_num = parse_int64_field(content, "target_num");
  g.target_den = parse_int64_field(content, "target_den");
  g.u_denom = parse_int64_field(content, "u_denom");
  g.u_max_num = parse_int64_field(content, "u_max_num");
  g.d0_num = parse_int64_field(content, "d0_num");
  g.d0_den = parse_int64_field(content, "d0_den");
  g.s0_num = parse_int64_field(content, "s0_num");
  g.s0_den = parse_int64_field(content, "s0_den");
  g.vc_num = parse_int64_field(content, "vc_num");
  g.vc_den = parse_int64_field(content, "vc_den");
  g.vcap_num = parse_int64_field(content, "vcap_num");
  g.vcap_den = parse_int64_field(content, "vcap_den");
  g.u_bands = parse_pair_array(content, "u_bands");
  for (auto [a, b] : parse_pair_array(content, "exterior_k_bands")) {
    g.exterior_k_bands.emplace_back(static_cast<int>(a), static_cast<int>(b));
  }
  for (auto [a, b] : parse_pair_array(content, "compact_k_bands")) {
    g.compact_k_bands.emplace_back(static_cast<int>(a), static_cast<int>(b));
  }
  return g;
}

void validate_grid_invariants(const GridData& g) {
  if (g.schema != "three-dim-kreiss-constant-grid-v1") {
    fail("unexpected schema: " + g.schema);
  }
  if (g.target_den <= 0 || g.target_num <= 0) fail("invalid target rational");
  // Claimed bound must not be looser than 27/4 (target_num / target_den <= 27 / 4):
  if (g.target_num * 4 > 27 * g.target_den) {
    fail("target exceeds claimed constant 27/4");
  }
  if (g.u_denom <= 0 || g.u_max_num != 28 * g.u_denom) {
    fail("u_max_num must equal 28 * u_denom to match LargeU.lean threshold u >= 28");
  }
  if (g.d0_den <= 0 || g.s0_den <= 0 || g.vc_den <= 0 || g.vcap_den <= 0) {
    fail("non-positive parameter denominator");
  }
  // Check 2 * S0 < D0 (triangle-inequality exhaustiveness of T1 u T2 u T3 on d_c >= D0):
  if (2 * g.s0_num * g.d0_den >= g.d0_num * g.s0_den) {
    fail("2 * S0 < D0 violated");
  }
  // Check S0 <= V0 < V_cap and exact partition constants V0 = 13/2, V_cap = 8, D0 = 14, S0 = 19/4:
  if (g.s0_num * g.vc_den > g.vc_num * g.s0_den) {
    fail("S0 <= V0 violated");
  }
  if (g.vc_num * g.vcap_den >= g.vcap_num * g.vc_den) {
    fail("V0 < V_cap violated");
  }
  if (g.d0_num != 14 || g.d0_den != 1 || g.s0_num != 19 || g.s0_den != 4 ||
      g.vc_num != 13 || g.vc_den != 2 || g.vcap_num != 8 || g.vcap_den != 1) {
    fail("unexpected exterior partition parameters");
  }
  // u_bands contiguity [0, u_max_num]:
  if (g.u_bands.empty() || g.u_bands.front().first != 0 || g.u_bands.back().second != g.u_max_num) {
    fail("u_bands does not span [0, 28]");
  }
  for (size_t i = 0; i < g.u_bands.size(); ++i) {
    if (g.u_bands[i].first >= g.u_bands[i].second) fail("non-positive u_band width");
    if (i > 0 && g.u_bands[i - 1].second != g.u_bands[i].first) {
      fail("gap or overlap in u_bands at index " + std::to_string(i));
    }
  }
  // exterior_k_bands contiguity [7, inf): note for 3 <= k <= 6, d_c <= 2*k <= 12 < 14 = D0.
  if (2 * 6 * g.d0_den >= g.d0_num) fail("exterior vacuity for k <= 6 violated");
  if (g.exterior_k_bands.empty() || g.exterior_k_bands.front().first != 7 ||
      g.exterior_k_bands.back().second != -1) {
    fail("exterior_k_bands must span [7, infinity)");
  }
  for (size_t i = 0; i < g.exterior_k_bands.size(); ++i) {
    auto [kl, kh] = g.exterior_k_bands[i];
    if (i + 1 < g.exterior_k_bands.size()) {
      if (kh < kl) fail("invalid finite exterior k_band");
      if (kh + 1 != g.exterior_k_bands[i + 1].first) {
        fail("gap or overlap in exterior_k_bands at index " + std::to_string(i));
      }
    } else {
      if (kl < 37 || kh != -1) fail("invalid infinite tail in exterior_k_bands");
    }
  }
  // compact_k_bands contiguity [3, inf):
  if (g.compact_k_bands.empty() || g.compact_k_bands.front().first != 3 ||
      g.compact_k_bands.back().second != -1) {
    fail("compact_k_bands must span [3, infinity)");
  }
  for (size_t i = 0; i < g.compact_k_bands.size(); ++i) {
    auto [kl, kh] = g.compact_k_bands[i];
    if (kh != kl && static_cast<int64_t>(kl) * g.d0_den <= g.d0_num) {
      fail("non-singleton compact_k_band must satisfy k_lo > D0");
    }
    if (i + 1 < g.compact_k_bands.size()) {
      if (kh < kl) fail("invalid finite compact k_band");
      if (kh + 1 != g.compact_k_bands[i + 1].first) {
        fail("gap or overlap in compact_k_bands at index " + std::to_string(i));
      }
    } else {
      if (kl < 37 || kh != -1) fail("invalid infinite tail in compact_k_bands");
    }
  }
}

// ---------------------------------------------------------------------------
// Outward-rounded metric helper primitives (exact identities, FE_UPWARD)
// ---------------------------------------------------------------------------

// Upper bound on |z_x - y| / |x - y| when z_x = (1 + beta) x, |z_x - x| = (rho/k) w_x,
// |x| = rho(1 - v_x/k), |y| = rho(1 - v_y/k), |x - y| >= (rho/k) D_min.
// Exact identity: |z_x - y|^2 = (1 + beta)|x - y|^2 + beta((1 + beta)|x|^2 - |y|^2).
inline double ray_dist_rho_hi(double wx_hi, double vx1, double vy1, double D_min, int k_lo) noexcept {
  double tri = up_add(1.0, up_div_pos(wx_hi, D_min));
  double kl = static_cast<double>(k_lo);
  if (vx1 >= dn_sub(kl, 0.125) || D_min <= 0.125) return tri;
  double den = dn_sub(1.0, up_div_pos(vx1, kl));
  if (den <= 0.0) return tri;
  double kb = up_div_pos(wx_hi, den); // >= k * beta
  // Since (1 + beta)*(1 - vx/k) = 1 + (wx - vx)/k,
  //   (1 + beta)*(1 - vx/k)^2 - (1 - vy/k)^2
  //     = (wx - 2*vx)/k - (wx - vx)*vx/k^2 + 2*vy/k - (vy/k)^2 <= (wx + 2*vy1)/k.
  // Multiplying by beta <= kb/k gives beta*((1+beta)|x|^2 - |y|^2) <= kb*(wx + 2*vy1)*(rho/k)^2.
  double term1 = up_add(1.0, up_div_pos(kb, kl));
  double num2 = up_mul_nn(kb, up_add(wx_hi, up_mul_nn(2.0, vy1)));
  double den2 = dn_mul_nn(D_min, D_min);
  double loc = up_sqrt(up_add(term1, up_div_pos(num2, den2)));
  return std::min(tri, loc);
}

// Lower bound on |z_x - z_y| / |x - y| for radial probes z_x (step sx), z_y (step sy).
inline double chord_lo_band(double vx0, double vx1, double vy0, double vy1, double D_min,
                            double u0, double u1, double sx, double sy, int k_lo, int k_hi) noexcept {
  double wx_hi = up_add(u1, up_add(vx1, sx));
  double wy_hi = up_add(u1, up_add(vy1, sy));
  double c_tri = dn_sub(1.0, up_div_pos(up_add(wx_hi, wy_hi), D_min));
  double vd1 = up_sub(vx1, vy0);
  double vd2 = up_sub(vy1, vx0);
  double v_diff = std::max({0.0, vd1, vd2});
  double kl = static_cast<double>(k_lo);
  double c_ray = 0.0;
  if (vx1 < dn_sub(kl, 0.0625) && vy1 < dn_sub(kl, 0.0625) && v_diff < D_min) {
    double scale_lo = 1.0;
    if (k_hi > 0) {
      double kh = static_cast<double>(k_hi);
      double n1 = dn_add(1.0, dn_div_pos(dn_add(u0, sx), kh));
      double d1 = up_sub(1.0, dn_div_pos(vx0, kh));
      double n2 = dn_add(1.0, dn_div_pos(dn_add(u0, sy), kh));
      double d2 = up_sub(1.0, dn_div_pos(vy0, kh));
      if (d1 > 0.0 && d2 > 0.0) {
        scale_lo = dn_mul_nn(dn_div_pos(n1, d1), dn_div_pos(n2, d2));
      }
    }
    double r_hi = up_div_pos(v_diff, D_min);
    double om = dn_sub(1.0, up_mul_nn(r_hi, r_hi));
    if (om > 0.0) c_ray = dn_sqrt(dn_mul_nn(scale_lo, om));
  }
  return std::max(c_tri, c_ray);
}

// Upper bound on |z_x - y| / |z_x - z_y| via exact identity:
// (1 + gamma)|z_x - y|^2 = |z_x - z_y|^2 + gamma * (|z_x|^2 - (1 + gamma)|y|^2),
// where z_y = (1 + gamma) y, gamma = (u + vy + sy) / (k - vy).
inline double zx_y_ov_zx_zy_hi(double sx, double sy, double vy0, double vy1,
                               double D_min, double c_xy_lo, double u0, double u1,
                               int k_lo, int k_hi, double fallback_hi) noexcept {
  double kl = static_cast<double>(k_lo);
  if (vy1 >= dn_sub(kl, 0.125) || c_xy_lo <= 0.01) return fallback_hi;
  double den_y = dn_sub(1.0, up_div_pos(vy1, kl));
  if (den_y <= 0.0) return fallback_hi;
  double k_gamma_hi = up_div_pos(up_add(u1, up_add(vy1, sy)), den_y);
  // (|z_x|^2 - (1 + gamma)|y|^2) / rho^2
  //   = (1 + (u + sx)/k)^2 - (1 + (u + sy)/k)*(1 - vy/k)
  //   = (u + 2*sx - sy + vy)/k + ((u + sx)^2 + (u + sy)*vy)/k^2!
  // Let num = u + 2*sx - sy + vy + ((u + sx)^2 + (u + sy)*vy)/k:
  double usx_hi = up_add(u1, sx);
  double q_hi = up_div_pos(up_add(up_mul_nn(usx_hi, usx_hi), up_mul_nn(up_add(u1, sy), vy1)), kl);
  double lin_hi = up_sub(up_add(u1, up_add(up_mul_nn(2.0, sx), vy1)), sy);
  double num_hi = up_add(lin_hi, q_hi);
  double cd_lo = dn_mul_nn(c_xy_lo, D_min);
  double cd2_lo = dn_mul_nn(cd_lo, cd_lo);
  if (cd2_lo <= 0.0) return fallback_hi;

  double loc = fallback_hi;
  if (num_hi <= 0.0) {
    if (k_hi > 0) {
      double kh = static_cast<double>(k_hi);
      double gamma_lo = dn_div_pos(dn_add(u0, dn_add(vy0, sy)), up_sub(kh, vy0));
      loc = up_div_pos(1.0, dn_sqrt(dn_add(1.0, gamma_lo)));
    } else {
      loc = 1.0;
    }
  } else {
    loc = up_sqrt(up_add(1.0, up_div_pos(up_mul_nn(k_gamma_hi, num_hi), cd2_lo)));
    if (k_hi > 0) {
      double kh = static_cast<double>(k_hi);
      double gamma_lo = dn_div_pos(dn_add(u0, dn_add(vy0, sy)), up_sub(kh, vy0));
      double M_hi = up_div_pos(up_mul_nn(kh, num_hi), cd2_lo);
      if (M_hi <= 1.0) {
        double num_r = up_add(1.0, up_mul_nn(gamma_lo, M_hi));
        double den_r = dn_add(1.0, gamma_lo);
        loc = std::min(loc, up_sqrt(up_div_pos(num_r, den_r)));
      } else {
        double gamma_hi = up_div_pos(k_gamma_hi, kl);
        double num_r = up_add(1.0, up_mul_nn(gamma_hi, M_hi));
        double den_r = dn_add(1.0, gamma_hi);
        loc = std::min(loc, up_sqrt(up_div_pos(num_r, den_r)));
      }
    }
  }
  return std::min(fallback_hi, loc);
}



// Exact outward-rounded midpoint Taylor sinc bound on |[p, q; zeta^k]| / (k * rho^{k-1})
// using |m^2 + c h^2|^2 = (|m|^2 - c |h|^2)^2 + 4 c (Re(m \bar{h}))^2,
// where 2 |Re(m \bar{h})| = (|p|^2 - |q|^2)/2 <= rho^2 * dv1 / k (with vp0 <= vq, dv1 >= vq - vp).
inline double dpq_sinc_hi(double ya, double vp0, double vp1, double vq0, double vq1,
                          double dv1, double dpq0, double dpq1, int k_lo, int k_hi) noexcept {
  double kl = static_cast<double>(k_lo);
  if (dpq1 >= 4.8 || vq1 >= dn_sub(kl, 0.2) || k_lo < 5) return 1e9;
  double rp_lo = dn_sub(1.0, up_div_pos(std::min(vp1, kl), kl));
  double rq_lo = dn_sub(1.0, up_div_pos(std::min(vq1, kl), kl));
  double dpq1_sq = up_mul_nn(dpq1, dpq1);
  double rm_sq_lo = std::max(0.0, dn_sub(dn_mul_nn(0.5, dn_add(dn_mul_nn(rp_lo, rp_lo), dn_mul_nn(rq_lo, rq_lo))),
                                         up_div_pos(dpq1_sq, dn_mul_nn(4.0, dn_mul_nn(kl, kl)))));
  double rm_sq_hi = 1.0;
  double vm_lo = dn_mul_nn(0.5, dn_add(vp0, vq0));
  double alpha_lo = dn_div_pos(static_cast<double>((k_lo - 1) * (k_lo - 2)), dn_mul_nn(6.0, dn_mul_nn(kl, kl)));
  double alpha_hi = up_div_pos(1.0, 6.0);
  if (k_hi > 0) {
    double kh = static_cast<double>(k_hi);
    double rp_hi = up_sub(1.0, dn_div_pos(std::min(vp0, kh), kh));
    double rq_hi = up_sub(1.0, dn_div_pos(std::min(vq0, kh), kh));
    double dpq0_sq = dn_mul_nn(dpq0, dpq0);
    rm_sq_hi = std::max(0.0, up_sub(up_mul_nn(0.5, up_add(up_mul_nn(rp_hi, rp_hi), up_mul_nn(rq_hi, rq_hi))),
                                    dn_div_pos(dpq0_sq, up_mul_nn(4.0, up_mul_nn(kh, kh)))));
    vm_lo = std::max(vm_lo, dn_mul_nn(kh, dn_sub(1.0, up_sqrt(rm_sq_hi))));
    alpha_hi = up_div_pos(static_cast<double>((k_hi - 1) * (k_hi - 2)), dn_mul_nn(6.0, dn_mul_nn(kh, kh)));
  }
  double c_lo = dn_mul_nn(0.25, dn_mul_nn(alpha_lo, dn_mul_nn(dpq0, dpq0)));
  double c_hi = up_mul_nn(0.25, up_mul_nn(alpha_hi, dpq1_sq));
  double d1 = std::max(up_sub(rm_sq_hi, c_lo), up_sub(c_hi, rm_sq_lo));
  double mod_quad = up_sqrt(up_add(up_mul_nn(d1, d1), up_mul_nn(alpha_hi, up_mul_nn(dv1, dv1))));
  double ym3 = up_mul_nn(ya, dec_band_hi(vm_lo, k_lo, k_hi, 3));
  double y_rem = up_mul_nn(ya, dec_band_hi(vp0, k_lo, k_hi, 5));
  double dpq1_4 = up_mul_nn(dpq1_sq, dpq1_sq);
  return up_add(up_mul_nn(ym3, mod_quad), up_mul_nn(up_div_pos(dpq1_4, 1920.0), y_rem));
}

// Exact outward-rounded bound on unnormalized |[a, b; (zeta - z) zeta^k]| (already incorporating rho^k
// via ya, yb, and dab_dd) for z = z_1 (is_b_probe=false, sign=-1) or z = z_2 (is_b_probe=true, sign=+1),
// via midpoint Taylor expansion around m = (a + b)/2.
inline double pq_cancel_pyth_hi(double ya, double yb, double vb0, double vb1,
                                double db0, double db1, double dab_dd,
                                double u0, double u1, double sv, double sign,
                                bool is_b_probe, int k_lo, int k_hi) noexcept {
  double vx0 = is_b_probe ? vb0 : 0.0;
  double vx1 = is_b_probe ? vb1 : 0.0;
  double wv_hi = up_add(u1, up_add(vx1, sv));
  double wv_lo = dn_add(u0, dn_add(vx0, sv));
  double y_target = is_b_probe ? ya : yb;
  double fallback = up_add(y_target, up_mul_nn(wv_hi, dab_dd));
  double kl = static_cast<double>(k_lo);
  if (k_lo < 5 || vx1 >= dn_sub(kl, 0.2)) return fallback;

  double rat_hi = up_div_pos(up_mul_nn(kl, wv_hi), dn_sub(kl, vx1));
  double rat_lo = (k_hi > 0)
      ? dn_div_pos(dn_mul_nn(static_cast<double>(k_hi), wv_lo), up_sub(static_cast<double>(k_hi), vx0))
      : wv_lo;
  double beta_hi = up_div_pos(wv_hi, dn_sub(kl, vx1));
  double beta_lo = (k_hi > 0)
      ? dn_div_pos(wv_lo, up_sub(static_cast<double>(k_hi), vx0))
      : 0.0;

  double rm_hi = 1.0;
  double vm_lo = dn_mul_nn(0.5, vb0);
  if (k_hi > 0) {
    double kh = static_cast<double>(k_hi);
    double rb_hi = up_sub(1.0, dn_div_pos(std::min(vb0, kh), kh));
    double rm_hi_sq = up_sub(up_mul_nn(0.5, up_add(1.0, up_mul_nn(rb_hi, rb_hi))),
                             dn_div_pos(dn_mul_nn(db0, db0), up_mul_nn(4.0, up_mul_nn(kh, kh))));
    rm_hi = up_sqrt(std::max(0.0, rm_hi_sq));
    vm_lo = std::max(vm_lo, dn_mul_nn(kh, dn_sub(1.0, rm_hi)));
  }

  double clin = std::max({up_sub(1.0, rat_lo), up_sub(rat_hi, 1.0), 0.0});
  // sign * (1 - rat): if sign > 0, in [1 - rat_hi, 1 - rat_lo], upper bound 1 - rat_lo;
  //                   if sign < 0, in [rat_lo - 1, rat_hi - 1], upper bound rat_hi - 1.
  double c_hi = (sign > 0.0) ? up_sub(1.0, rat_lo) : up_sub(rat_hi, 1.0);
  double cross_hi = 0.0;
  if (c_hi >= 0.0) {
    double vb_fac_hi = (k_hi > 0)
        ? up_mul_nn(vb1, up_sub(1.0, dn_div_pos(vb0, up_mul_nn(2.0, static_cast<double>(k_hi)))))
        : vb1;
    cross_hi = up_mul_nn(c_hi, up_mul_nn(up_add(1.0, beta_hi), vb_fac_hi));
  } else {
    // c_hi < 0: negative cross-term, need LOWER bound on |c_hi| * (1 + beta) * vb_fac to subtract safely!
    double abs_c_lo = -c_hi;
    double vb_fac_lo = dn_mul_nn(vb0, std::max(0.0, dn_sub(1.0, up_div_pos(vb1, dn_mul_nn(2.0, kl)))));
    double neg_mag_lo = dn_mul_nn(abs_c_lo, dn_mul_nn(dn_add(1.0, beta_lo), vb_fac_lo));
    cross_hi = -neg_mag_lo;
  }

  double t1 = up_mul_nn(clin, rm_hi);
  double t2 = up_mul_nn(up_add(1.0, beta_hi), up_mul_nn(0.5, db1));
  double rad_sq = up_add(up_add(up_mul_nn(t1, t1), up_mul_nn(t2, t2)), cross_hi);
  double mod_z_hi = up_sqrt(std::max(0.0, rad_sq));

  double l1_lo = dn_mul_nn(dn_div_pos(static_cast<double>(k_lo - 2), dn_mul_nn(3.0, kl)), rat_lo);
  double l1_hi = (k_hi > 0)
      ? up_mul_nn(up_div_pos(static_cast<double>(k_hi - 2), dn_mul_nn(3.0, static_cast<double>(k_hi))), rat_hi)
      : up_div_pos(rat_hi, 3.0);
  double l1 = std::max({up_sub(1.0, l1_lo), up_sub(l1_hi, 1.0), 0.0});
  double ym1 = up_mul_nn(ya, dec_band_hi(vm_lo, k_lo, k_hi, 1));
  double ym2 = up_mul_nn(ya, dec_band_hi(vm_lo, k_lo, k_hi, 2));
  double db1_sq = up_mul_nn(db1, db1);
  double db1_3 = up_mul_nn(db1_sq, db1);
  double db1_4 = up_mul_nn(db1_sq, db1_sq);
  double zeta_z_hi = up_add(wv_hi, up_mul_nn(0.5, db1));
  double rem = up_add(
      up_mul_nn(0.125, up_mul_nn(db1_sq, up_mul_nn(l1, ym2))),
      up_mul_nn(ya, up_add(up_div_pos(db1_4, 384.0),
                    up_add(up_div_pos(up_mul_nn(zeta_z_hi, db1_4), 1920.0),
                           up_div_pos(up_mul_nn(up_add(1.0, beta_hi), db1_3), 48.0)))));
  return std::min(fallback, up_add(up_mul_nn(mod_z_hi, ym1), rem));
}

// Convex-endpoint upper bound on sqrt(max(0, W^2 + H^2 - W * dv)) for W in [wm_lo, wm_hi]:
inline double midpoint_ray_p_hi(double wm_lo, double wm_hi, double dpq1, double dv0) noexcept {
  double h2 = up_mul_nn(0.25, up_mul_nn(dpq1, dpq1));
  double f_lo = up_sub(up_add(up_mul_nn(wm_lo, wm_lo), h2), dn_mul_nn(wm_lo, dv0));
  double f_hi = up_sub(up_add(up_mul_nn(wm_hi, wm_hi), h2), dn_mul_nn(wm_hi, dv0));
  return up_sqrt(std::max({0.0, f_lo, f_hi}));
}

// Convex-endpoint upper bound on sqrt(max(0, (W^2 + H^2)^2 - W^2 * dv^2)) for W in [wm_lo, wm_hi]:
inline double midpoint_ray_prod_hi(double wm_lo, double wm_hi, double dpq1, double dv0) noexcept {
  double h2 = up_mul_nn(0.25, up_mul_nn(dpq1, dpq1));
  double dv2 = dn_mul_nn(dv0, dv0);
  auto eval_ep = [&](double w) noexcept {
    double w2_hi = up_mul_nn(w, w);
    double w2_lo = dn_mul_nn(w, w);
    double s = up_add(w2_hi, h2);
    return up_sub(up_mul_nn(s, s), dn_mul_nn(w2_lo, dv2));
  };
  return up_sqrt(std::max({0.0, eval_ep(wm_lo), eval_ep(wm_hi)}));
}

// ---------------------------------------------------------------------------
// PART 1: Exterior Regime (d_c >= D0 = 14, k >= 7, u in [0, 28])
//   1A: DeepInterior (min(vb, vc) >= V0 = 13/2 = 6.5)
//   1B: T3 (db >= S0 = 19/4, dbc >= S0 = 19/4, (wb, wc) in [0, V_cap]^2 \ [V0, V_cap]^2, V_cap = 8)
//   1C: T1 (0 <= db = vb + eb <= S0 = 19/4, wc in [0, V_cap = 8])
//   1D: T2 (0 <= dbc = dv + ebc <= S0 = 19/4, vx in [0, V0 = 6.5])
// ---------------------------------------------------------------------------

double deep_interior_cell_hi(double u0, double u1, int k_lo, int k_hi,
                             double V0, double D0, double S0) noexcept {
  int k_min = std::max(k_lo, static_cast<int>(std::ceil(0.5 * (D0 + V0))));
  if (k_hi > 0 && k_min > k_hi) return 0.0;
  double ya = ya_band_hi(k_min, u0);
  double dec0_V0 = exp_hi16(V0);
  double dec1_V0 = dec_band_hi(V0, k_min, k_hi, 1);
  double D1 = up_mul_nn(4.0, V0); // 4 * V0 = 26.0 for V0 = 13/2

  // Case 1: min(vb, vc) >= max(V0, 0.25 * dc)
  double dc_cut = (k_hi > 0) ? std::min(D1, up_sub(2.0 * static_cast<double>(k_hi), V0)) : D1;
  double dc1_dec1 = up_mul_nn(dc_cut, dec1_V0);
  double dc2_dec1 = up_mul_nn(up_mul_nn(dc_cut, dc_cut), dec1_V0);
  double dc1_dec0 = up_mul_nn(dc_cut, dec0_V0);
  double val_1 = 1e9;
  constexpr std::array<std::pair<double, double>, 3> st_list = {{{0.65, 0.80}, {0.80, 0.95}, {1.00, 1.15}}};
  for (auto [sf, tf] : st_list) {
    double s = std::max(0.70, dn_mul_nn(sf, u1));
    double tau = std::max(0.85, dn_mul_nn(tf, u1));
    double w = up_add(u1, s);
    double ra = up_hypot(w, tau);
    double rb_r = up_add(1.0, up_div_pos(ra, V0));
    double rc_r = up_add(1.0, up_div_pos(ra, D0));
    double fac = up_div_pos(ra, dn_mul_nn(2.0, dn_mul_nn(s, tau)));
    double t_a = up_mul_nn(ya, up_mul_nn(up_mul_nn(ra, fac), up_mul_nn(rb_r, rc_r)));
    double t_b = up_mul_nn(ya, up_mul_nn(fac, up_mul_nn(up_mul_nn(rb_r, rc_r),
                           up_add(dc1_dec0, up_mul_nn(ra, dec0_V0)))));
    double quad_bc = up_add(dc2_dec1, up_add(up_mul_nn(2.0, up_mul_nn(ra, dc1_dec1)),
                            up_mul_nn(up_mul_nn(ra, ra), dec1_V0)));
    double t_bc = up_mul_nn(ya, up_mul_nn(fac, up_mul_nn(rc_r,
                            up_add(quad_bc, up_add(dc1_dec0, up_mul_nn(ra, dec0_V0))))));
    double psi = up_mul_nn(ya, up_add(
        up_div_pos(up_mul_nn(ra, ra), dn_mul_nn(V0, D0)),
        up_add(up_mul_nn(dec0_V0, up_mul_nn(rb_r, rc_r)),
               up_mul_nn(rc_r, up_add(up_add(dc1_dec1, up_mul_nn(ra, dec1_V0)),
                                      up_mul_nn(2.0, dec0_V0))))));
    val_1 = std::min(val_1, up_add(psi, up_mul_nn(2.0, up_add(t_a, up_add(t_b, t_bc)))));
  }

  if (k_hi > 0 && up_sub(2.0 * static_cast<double>(k_hi), V0) <= D1) return val_1;
  int k_min2 = std::max(k_min, static_cast<int>(std::ceil(0.5 * (D1 + V0))));
  if (k_hi > 0 && k_min2 > k_hi) return val_1;
  double ya2 = ya_band_hi(k_min2, u0);
  double dec1_V0_2 = dec_band_hi(V0, k_min2, k_hi, 1);
  double sa = std::max(0.80, dn_mul_nn(0.80, u1));
  double wa = up_add(u1, sa);
  double wa_ov_sa = up_div_pos(wa, sa);

  // Case 2a: dbc >= S0, vc <= 0.25 * dc, dc >= D1 = 4 * V0 (= 26)
  double c13_lo = dn_mul_nn(0.25, dn_sqrt(15.0));
  double r1b = up_add(1.0, up_div_pos(wa, V0));
  double r1c = up_add(1.0, up_div_pos(wa, D1));
  double r3a = up_add(1.3125, up_div_pos(up_add(u1, 1.0), D1));
  double z3a_ov_z13 = up_add(1.0, up_div_pos(wa, dn_mul_nn(c13_lo, D1)));
  double u1_v0_s0 = up_div_pos(up_add(up_add(u1, 1.0), up_mul_nn(1.25, V0)), S0);
  double wc_ec_ov_dbc = up_mul_nn(u1_v0_s0, dec0_V0);
  double r3b_eb = up_mul_nn(up_add(2.25, u1_v0_s0), dec0_V0);
  double r3b_ec = up_mul_nn(up_add(1.0, u1_v0_s0), dec0_V0);
  double z3b_ov_dc = up_add(2.3125, up_div_pos(up_add(u1, 1.0), D1));

  double psi_2a = up_mul_nn(ya2, up_add(up_mul_nn(up_div_pos(wa, V0), r3a),
                  up_add(up_mul_nn(r1b, r3b_eb), up_mul_nn(r1c, wc_ec_ov_dbc))));
  double p3_R1_2a = up_mul_nn(ya2, up_mul_nn(
      up_add(up_mul_nn(r3a, r1b), up_add(up_mul_nn(r1b, r3b_eb), up_mul_nn(r1c, wc_ec_ov_dbc))),
      up_mul_nn(wa_ov_sa, up_div_pos(r1c, c13_lo))));
  double p1_R3_2a = up_mul_nn(ya2, up_mul_nn(
      up_add(up_mul_nn(up_div_pos(wa, V0), z3b_ov_dc),
             up_add(up_mul_nn(r1b, r3b_eb), up_mul_nn(r1c, r3b_ec))),
      up_mul_nn(up_add(u1, 5.0), z3a_ov_z13)));
  double val_2a = up_add(psi_2a, up_add(p3_R1_2a, p1_R3_2a));

  // Case 2bi: dbc >= S0, vc > 0.25*dc, vb <= min(0.25*dc, 0.5*db)
  double c12_lo = dn_mul_nn(0.5, dn_sqrt(3.0));
  double twoV0 = dn_mul_nn(2.0, V0);
  double r1b_2 = up_add(1.0, up_div_pos(wa, twoV0));
  double r1c_2 = r1c;
  double r2a_2 = up_add(1.625, up_div_pos(up_add(u1, 1.0), twoV0));
  double z2a_ov_z12 = up_add(1.0, up_div_pos(wa, dn_mul_nn(c12_lo, twoV0)));
  double psi_2bi = up_mul_nn(ya2, up_add(up_mul_nn(up_div_pos(wa, twoV0), r2a_2),
                   up_add(up_mul_nn(r1b_2, wc_ec_ov_dbc), up_mul_nn(r1c_2, r3b_eb))));
  double b_term_p2 = std::max(
      up_mul_nn(up_add(0.625, up_div_pos(up_add(u1, 1.0), twoV0)),
                up_mul_nn(up_mul_nn(2.0, r1c_2), dec0_V0)),
      up_mul_nn(up_mul_nn(2.0, r1c_2), wc_ec_ov_dbc));
  double p2_R1_2bi = up_mul_nn(ya2, up_mul_nn(
      up_add(up_mul_nn(r2a_2, r1c_2), up_add(b_term_p2, up_mul_nn(r1c_2, r3b_eb))),
      up_mul_nn(wa_ov_sa, up_div_pos(r1b_2, c12_lo))));
  double p1_R2_2bi = up_mul_nn(ya2, up_mul_nn(
      up_add(up_mul_nn(up_div_pos(wa, twoV0), z3b_ov_dc),
             up_add(up_mul_nn(r1b_2, r3b_ec), up_mul_nn(r1c_2, r3b_eb))),
      up_mul_nn(up_add(u1, 5.0), z2a_ov_z12)));
  double val_2bi = up_add(psi_2bi, up_add(p2_R1_2bi, p1_R2_2bi));

  // Case 2bii: dbc >= S0, vc > 0.25*dc, 0.5*db < vb <= 0.25*dc (=> db < 0.5*dc => dbc > 0.5*dc)
  double db_eb = up_mul_nn(up_mul_nn(2.0, V0), dec0_V0);
  double dc_ec = up_mul_nn(D1, dec0_V0);
  double val_2bii = 1e9;
  for (int idx = 0; idx < 2; ++idx) {
    auto [sf, tf] = st_list[idx];
    double s = std::max(0.70, dn_mul_nn(sf, u1));
    double tau = std::max(0.85, dn_mul_nn(tf, u1));
    double w = up_add(u1, s);
    double ra = up_hypot(w, tau);
    double rb_r = up_add(1.0, up_div_pos(ra, V0));
    double rc_r = up_add(1.0, up_div_pos(ra, D1));
    double zc_ov_dbc = up_mul_nn(2.0, rc_r);
    double fac = up_div_pos(ra, dn_mul_nn(2.0, dn_mul_nn(s, tau)));
    double t_phi = up_mul_nn(ya2, up_mul_nn(fac, up_add(
        up_mul_nn(ra, up_mul_nn(rb_r, rc_r)),
        up_add(up_mul_nn(up_mul_nn(rb_r, zc_ov_dbc), up_add(db_eb, up_mul_nn(ra, dec0_V0))),
               up_mul_nn(up_mul_nn(rc_r, zc_ov_dbc), up_add(up_mul_nn(0.5, dc_ec), up_mul_nn(ra, dec0_V0)))))));
    double psi_l = up_mul_nn(ya2, up_add(
        up_div_pos(up_mul_nn(ra, ra), dn_mul_nn(V0, D1)),
        up_mul_nn(dec0_V0, up_add(up_mul_nn(rb_r, up_add(1.0, up_div_pos(up_mul_nn(2.0, ra), D1))),
                                  up_mul_nn(rc_r, zc_ov_dbc)))));
    val_2bii = std::min(val_2bii, up_add(psi_l, up_mul_nn(2.0, t_phi)));
  }

  // Case 3: dbc < S0 = 4.75, dc >= D1 = 4 * V0 (= 26), min(vb, vc) < 0.25 * dc
  // Construct all non-dyadic rational constants (7/20, 12/5, 14/25, 8/5, 16/5, 39/10, 191/100)
  // from exact binary64 integers with strict outward directed rounding.
  double db_min3 = dn_sub(D1, S0);
  double vm_ov_dc_hi = up_add(0.25, up_div_pos(up_mul_nn(0.5, S0), D1));
  double A_min = dn_add(1.5, dn_mul_nn(dn_div_pos(7.0, 20.0), V0));
  double rad_lo = dn_sub(1.0, up_div_pos(up_mul_nn(0.5, S0), D1));
  double chord_sq_lo = dn_sub(dn_mul_nn(rad_lo, rad_lo), up_mul_nn(vm_ov_dc_hi, vm_ov_dc_hi));
  if (chord_sq_lo <= 0.0) return 1e9;
  double tau_ov_dc_hi = up_add(up_div_pos(12.0, dn_mul_nn(5.0, D1)),
                               up_mul_nn(up_div_pos(14.0, 25.0), vm_ov_dc_hi));
  double c0j_3 = dn_sub(dn_sqrt(chord_sq_lo), tau_ov_dc_hi);
  if (c0j_3 <= 0.0625) return 1e9;
  double zja_ov_z0j = up_add(1.0, up_div_pos(wa, dn_mul_nn(c0j_3, D1)));
  double wx_ov_A = up_add(up_div_pos(27.0, 7.0),
                          up_div_pos(std::max(0.0, up_sub(u1, dn_div_pos(30.0, 7.0))), A_min));
  double B_ov_A = up_add(up_hypot(wx_ov_A, up_div_pos(8.0, 5.0)),
                         up_div_pos(up_mul_nn(0.5, S0), A_min));
  double zb_zc_ov_2st = up_div_pos(up_mul_nn(B_ov_A, B_ov_A), dn_div_pos(16.0, 5.0)); // 2 * (8/5) = 16/5
  double c39_10_hi = up_div_pos(39.0, 10.0);
  double c191_100_hi = up_div_pos(191.0, 100.0);
  double B_at_V0 = up_add(up_add(u1, up_add(c39_10_hi, up_mul_nn(0.5, S0))),
                          up_mul_nn(c191_100_hi, up_add(up_mul_nn(0.5, S0), V0)));
  double B1_dec1 = up_mul_nn(B_at_V0, dec1_V0_2);
  double B2_dec1 = up_mul_nn(up_mul_nn(B_at_V0, B_at_V0), dec1_V0_2);
  double B1_dec0 = up_mul_nn(B_at_V0, dec0_V0);
  double B2_dec0 = up_mul_nn(up_mul_nn(B_at_V0, B_at_V0), dec0_V0);
  double zj_a_ov_dc3 = up_add(up_add(1.0, up_div_pos(up_mul_nn(0.5, S0), D1)),
                              up_add(up_mul_nn(c191_100_hi, vm_ov_dc_hi),
                                     up_div_pos(up_add(u1, c39_10_hi), D1)));
  double r0b_3 = up_add(1.0, up_div_pos(wa, db_min3));
  double r0c_3 = up_add(1.0, up_div_pos(wa, D1));
  double D1_sq = dn_mul_nn(D1, D1);
  double c0j_sq = dn_mul_nn(c0j_3, c0j_3);
  double rem0 = up_div_pos(up_add(up_div_pos(B2_dec0, D1_sq),
                                  up_div_pos(up_add(B2_dec1, up_mul_nn(2.0, B1_dec0)), D1)),
                           c0j_sq);
  double T0 = up_mul_nn(ya2, up_mul_nn(up_mul_nn(r0b_3, r0c_3),
              up_mul_nn(wa_ov_sa, up_add(up_mul_nn(zja_ov_z0j, zja_ov_z0j), rem0))));
  double psi_02 = up_mul_nn(ya2, up_add(
      up_mul_nn(up_div_pos(wa, db_min3), zj_a_ov_dc3),
      up_add(up_mul_nn(r0b_3, up_div_pos(B1_dec0, D1)),
             up_add(up_mul_nn(r0c_3, up_add(B1_dec1, dec0_V0)), up_div_pos(B1_dec0, D1)))));
  double T12 = up_mul_nn(2.0, up_mul_nn(psi_02, up_mul_nn(zja_ov_z0j, zb_zc_ov_2st)));
  double val_3 = up_add(T0, T12);

  return std::max({val_1, val_2a, val_2bi, val_2bii, val_3});
}

// T3 box check on (wb, wc) in [0, V_cap]^2 \ [V0, V_cap]^2 across the 4 exhaustive subcases:
//   sub = 0: dbc >= 0.5*dc (>= 7), S0 <= db <= 16, dc >= D0 = 14
//   sub = 1: dbc >= 0.5*dc (>= 7), db >= 16,       dc >= D0 = 14
//   sub = 2: S0 <= dbc <= 0.5*dc (=> db >= 0.5*dc >= 7), 7 <= db <= 16, dc >= D0 = 14
//   sub = 3: S0 <= dbc <= 0.5*dc (=> db >= 0.5*dc >= 7), db >= 16,      dc >= D0 = 14
bool check_T3_box(double u0, double u1, double wb0, double wb1, double wc0, double wc1,
                  int k_lo, int k_hi, double V0, double V_cap, double D0, double S0,
                  double target_lo) noexcept {
  if (wb0 >= V0 && wc0 >= V0) return true; // Discharged by DeepInterior!
  if (k_hi > 0) {
    double two_kh = 2.0 * static_cast<double>(k_hi);
    if (up_sub(two_kh, wc0) < D0 || up_sub(two_kh, wb0) < S0) return true;
  }
  // Downward-rounded half-sums guarantee std::ceil(...) <= exact integer k threshold.
  int k_eff = std::max({k_lo,
                        static_cast<int>(std::ceil(dn_mul_nn(0.5, dn_add(D0, wc0)))),
                        static_cast<int>(std::ceil(dn_mul_nn(0.5, dn_add(S0, wb0))))});
  if (k_hi > 0 && k_eff > k_hi) return true;

  double ya = ya_band_hi(k_eff, u0);
  double yb = up_mul_nn(ya, dec_band_hi(wb0, k_eff, k_hi, 0));
  double yc = up_mul_nn(ya, dec_band_hi(wc0, k_eff, k_hi, 0));
  bool b_valid = (wb1 < dn_sub(V_cap, 1e-6)) && (wb1 < dn_sub(static_cast<double>(k_eff), 0.125));
  bool c_valid = (wc1 < dn_sub(V_cap, 1e-6)) && (wc1 < dn_sub(static_cast<double>(k_eff), 0.125));

  // Exhaustive 4-subcase partition of T3 (db >= S0, dbc >= S0, dc >= D0):
  //   sub = 0: dbc >= 0.5*dc, S0 <= db <= 16.0
  //   sub = 1: dbc >= 0.5*dc, db >= 16.0
  //   sub = 2: S0 <= dbc <= 0.5*dc (=> db >= 0.5*dc >= 7.0), 7.0 <= db <= 16.0 (=> dc <= 2*db <= 32.0)
  //   sub = 3: S0 <= dbc <= 0.5*dc, db >= 16.0
  for (int sub = 0; sub < 4; ++sub) {
    bool is_dbc_half = (sub == 0 || sub == 1);
    bool is_db_small = (sub == 0 || sub == 2);
    double raw_db_min = (sub == 0) ? S0 : ((sub == 2) ? dn_mul_nn(0.5, D0) : 16.0);
    double db_min = std::max(wb0, raw_db_min);
    if (is_db_small && db_min > 16.0) continue;
    double dv_lo = (!c_valid && wb1 < wc0) ? dn_sub(wc0, wb1)
                 : ((!b_valid && wc1 < wb0) ? dn_sub(wb0, wc1)
                 : ((b_valid && c_valid) ? std::max({0.0, dn_sub(wb0, wc1), dn_sub(wc0, wb1)}) : 0.0));
    double dbc_min = std::max(dv_lo, is_dbc_half ? dn_mul_nn(0.5, D0) : S0);
    if (k_hi > 0 && up_sub(2.0 * static_cast<double>(k_hi), wb0) < db_min) continue;
    int kl_sub = std::max(k_eff, static_cast<int>(std::ceil(dn_mul_nn(0.5, dn_add(db_min, wb0)))));
    if (k_hi > 0 && kl_sub > k_hi) continue;
    bool ok = false;

    // 1) 3-RAY when both b_valid and c_valid:
    if (b_valid && c_valid) {
      const std::array<double, 6> s_list = {0.55, 0.95, 1.5, 2.3, 3.3, std::max(0.8, dn_mul_nn(0.85, u1))};
      for (double s : s_list) {
        double wa = up_add(u1, s);
        double wb = up_add(u1, up_add(wb1, s));
        double wc = up_add(u1, up_add(wc1, s));
        double c12 = chord_lo_band(0.0, 0.0, wb0, wb1, db_min, u0, u1, s, s, kl_sub, k_hi);
        double c13 = chord_lo_band(0.0, 0.0, wc0, wc1, D0, u0, u1, s, s, kl_sub, k_hi);
        double c23 = chord_lo_band(wb0, wb1, wc0, wc1, dbc_min, u0, u1, s, s, kl_sub, k_hi);
        if (c12 > 0.05 && c13 > 0.05 && c23 > 0.05) {
          double r1b = ray_dist_rho_hi(wa, 0.0, wb1, db_min, kl_sub);
          double r1c = ray_dist_rho_hi(wa, 0.0, wc1, D0, kl_sub);
          double r2a = ray_dist_rho_hi(wb, wb1, 0.0, db_min, kl_sub);
          double r2c = ray_dist_rho_hi(wb, wb1, wc1, dbc_min, kl_sub);
          double r3a = ray_dist_rho_hi(wc, wc1, 0.0, D0, kl_sub);
          double r3b = ray_dist_rho_hi(wc, wc1, wb1, dbc_min, kl_sub);
          double z1b_12 = zx_y_ov_zx_zy_hi(s, s, wb0, wb1, db_min, c12, u0, u1, kl_sub, k_hi, up_div_pos(r1b, c12));
          double z1c_13 = zx_y_ov_zx_zy_hi(s, s, wc0, wc1, D0, c13, u0, u1, kl_sub, k_hi, up_div_pos(r1c, c13));
          double z2a_12 = zx_y_ov_zx_zy_hi(s, s, 0.0, 0.0, db_min, c12, u0, u1, kl_sub, k_hi, up_div_pos(r2a, c12));
          double z2c_23 = zx_y_ov_zx_zy_hi(s, s, wc0, wc1, dbc_min, c23, u0, u1, kl_sub, k_hi, up_div_pos(r2c, c23));
          double z3a_13 = zx_y_ov_zx_zy_hi(s, s, 0.0, 0.0, D0, c13, u0, u1, kl_sub, k_hi, up_div_pos(r3a, c13));
          double z3b_23 = zx_y_ov_zx_zy_hi(s, s, wb0, wb1, dbc_min, c23, u0, u1, kl_sub, k_hi, up_div_pos(r3b, c23));
          double psi23 = up_add(up_mul_nn(ya, up_mul_nn(r2a, r3a)),
                         up_add(up_mul_nn(yb, up_mul_nn(up_div_pos(wb, db_min), r3b)),
                                up_mul_nn(yc, up_mul_nn(r2c, up_div_pos(wc, D0)))));
          double psi13 = up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db_min), r3a)),
                         up_add(up_mul_nn(yb, up_mul_nn(r1b, r3b)),
                                up_mul_nn(yc, up_mul_nn(r1c, up_div_pos(wc, dbc_min)))));
          double psi12 = up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db_min), r2a)),
                         up_add(up_mul_nn(yb, up_mul_nn(r1b, up_div_pos(wb, dbc_min))),
                                up_mul_nn(yc, up_mul_nn(r1c, r2c))));
          double R1 = up_mul_nn(up_div_pos(wa, s), up_mul_nn(z1b_12, z1c_13));
          double R2 = up_mul_nn(up_div_pos(wb, s), up_mul_nn(z2a_12, z2c_23));
          double R3 = up_mul_nn(up_div_pos(wc, s), up_mul_nn(z3a_13, z3b_23));
          double env = up_add(up_mul_nn(psi23, R1), up_add(up_mul_nn(psi13, R2), up_mul_nn(psi12, R3)));
          if (env <= target_lo) { ok = true; break; }
        }
      }
    }

    // 2) 2-RAY on (a, b) when b_valid:
    if (!ok && b_valid) {
      constexpr std::array<std::pair<double, double>, 7> ss_list = {
          {{0.6, 0.6}, {1.0, 1.0}, {1.6, 1.6}, {0.8, 1.8}, {1.8, 0.8}, {0.9, 3.0}, {1.1, 4.5}}};
      for (auto [sa, sb] : ss_list) {
        double wa = up_add(u1, sa);
        double wb = up_add(u1, up_add(wb1, sb));
        double c12 = chord_lo_band(0.0, 0.0, wb0, wb1, db_min, u0, u1, sa, sb, kl_sub, k_hi);
        if (c12 > 0.05) {
          double r1b = ray_dist_rho_hi(wa, 0.0, wb1, db_min, kl_sub);
          double r1c = up_add(1.0, up_div_pos(wa, D0));
          double r2a = ray_dist_rho_hi(wb, wb1, 0.0, db_min, kl_sub);
          double r2c = up_add(1.0, up_div_pos(wb, dbc_min));
          double z1b_12 = zx_y_ov_zx_zy_hi(sa, sb, wb0, wb1, db_min, c12, u0, u1, kl_sub, k_hi, up_div_pos(r1b, c12));
          double z2a_12 = zx_y_ov_zx_zy_hi(sb, sa, 0.0, 0.0, db_min, c12, u0, u1, kl_sub, k_hi, up_div_pos(r2a, c12));
          double z2c_ov_db_dc = up_add(up_div_pos(1.0, db_min), up_div_pos(r2a, D0));
          double wb_z1c_ov_db_dbc = is_dbc_half
              ? up_mul_nn(up_div_pos(wb, db_min), up_mul_nn(2.0, r1c))
              : up_mul_nn(up_mul_nn(2.0, r1c), up_div_pos(wb, dbc_min));
          double psi12 = up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db_min), r2a)),
                         up_add(up_mul_nn(yb, up_mul_nn(r1b, up_div_pos(wb, dbc_min))),
                                up_mul_nn(yc, up_mul_nn(r1c, r2c))));
          double p2_R1 = up_mul_nn(
              up_add(up_mul_nn(ya, up_mul_nn(r2a, r1c)),
                     up_add(up_mul_nn(yb, wb_z1c_ov_db_dbc),
                            up_mul_nn(yc, up_mul_nn(r2c, r1c)))),
              up_mul_nn(up_div_pos(wa, sa), z1b_12));
          double p1_R2 = up_mul_nn(
              up_add(up_mul_nn(ya, up_mul_nn(wa, z2c_ov_db_dc)),
                     up_add(up_mul_nn(yb, up_mul_nn(r1b, r2c)),
                            up_mul_nn(yc, up_mul_nn(r1c, r2c)))),
              up_mul_nn(up_div_pos(wb, sb), z2a_12));
          if (up_add(psi12, up_add(p2_R1, p1_R2)) <= target_lo) { ok = true; break; }
        }
      }
    }

    // 3) 2-RAY on (a, c) when c_valid:
    if (!ok && c_valid) {
      constexpr std::array<std::pair<double, double>, 7> ss_list = {
          {{0.6, 0.6}, {1.0, 1.0}, {1.6, 1.6}, {0.8, 1.8}, {1.8, 0.8}, {0.9, 3.0}, {1.1, 4.5}}};
      for (auto [sa, sc] : ss_list) {
        double wa = up_add(u1, sa);
        double wc = up_add(u1, up_add(wc1, sc));
        double c13 = chord_lo_band(0.0, 0.0, wc0, wc1, D0, u0, u1, sa, sc, kl_sub, k_hi);
        if (c13 > 0.05) {
          double r1b = up_add(1.0, up_div_pos(wa, db_min));
          double r1c = ray_dist_rho_hi(wa, 0.0, wc1, D0, kl_sub);
          double r3a = ray_dist_rho_hi(wc, wc1, 0.0, D0, kl_sub);
          double r3b = up_add(1.0, up_div_pos(wc, dbc_min));
          double z1c_13 = zx_y_ov_zx_zy_hi(sa, sc, wc0, wc1, D0, c13, u0, u1, kl_sub, k_hi, up_div_pos(r1c, c13));
          double z3a_13 = zx_y_ov_zx_zy_hi(sc, sa, 0.0, 0.0, D0, c13, u0, u1, kl_sub, k_hi, up_div_pos(r3a, c13));
          double z3b_ov_db_dc = up_add(up_div_pos(1.0, D0), up_div_pos(r3a, db_min));
          double wc_z1b_ov_dc_dbc = up_mul_nn(up_add(1.0, up_div_pos(wa, D0)), up_div_pos(wc, dbc_min));
          double psi13 = up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db_min), r3a)),
                         up_add(up_mul_nn(yb, up_mul_nn(r1b, r3b)),
                                up_mul_nn(yc, up_mul_nn(r1c, up_div_pos(wc, dbc_min)))));
          double p3_R1 = up_mul_nn(
              up_add(up_mul_nn(ya, up_mul_nn(r3a, r1b)),
                     up_add(up_mul_nn(yb, up_mul_nn(r3b, r1b)),
                            up_mul_nn(yc, wc_z1b_ov_dc_dbc))),
              up_mul_nn(up_div_pos(wa, sa), z1c_13));
          double p1_R3 = up_mul_nn(
              up_add(up_mul_nn(ya, up_mul_nn(wa, z3b_ov_db_dc)),
                     up_add(up_mul_nn(yb, up_mul_nn(r1b, r3b)),
                            up_mul_nn(yc, up_mul_nn(r1c, r3b)))),
              up_mul_nn(up_div_pos(wc, sc), z3a_13));
          if (up_add(psi13, up_add(p3_R1, p1_R3)) <= target_lo) { ok = true; break; }
        }
      }
    }

    // 4) 2-pt tangential around a when db <= 16.0 (sub == 0 or sub == 2):
    //    - In sub == 0: db <= 16.0, dbc >= 0.5*dc => |z_j - c|/dbc <= 2*(1 + ra/D0)!
    //    - In sub == 2: db <= 16.0, dc <= 2*db <= 32.0, dbc >= dbc_min => |z_j - c|/dbc <= (32.0 + ra)/dbc_min!
    if (!ok && is_db_small) {
      for (auto [sf, tf] : std::array<std::pair<double, double>, 2>{{{0.7, 0.85}, {0.9, 1.05}}}) {
        double s = std::max(0.75, dn_mul_nn(sf, u1));
        double tau = std::max(0.90, dn_mul_nn(tf, u1));
        double w = up_add(u1, s);
        double ra = up_hypot(w, tau);
        double r_b = up_add(1.0, up_div_pos(ra, db_min));
        double r_c = up_add(1.0, up_div_pos(ra, D0));
        double zjb_hi = up_add(16.0, ra);
        double zjc_ov_dbc = is_dbc_half
            ? up_mul_nn(2.0, r_c)
            : up_div_pos(up_add(32.0, ra), dbc_min);
        double fac = up_div_pos(ra, dn_mul_nn(2.0, dn_mul_nn(s, tau)));
        double t_phi = up_mul_nn(fac, up_add(
            up_mul_nn(ya, up_mul_nn(ra, up_mul_nn(r_b, r_c))),
            up_add(up_mul_nn(yb, up_mul_nn(r_b, up_mul_nn(zjb_hi, zjc_ov_dbc))),
                   up_mul_nn(yc, up_mul_nn(r_c, up_mul_nn(zjc_ov_dbc, zjb_hi))))));
        double psi = up_add(up_mul_nn(ya, up_div_pos(up_mul_nn(ra, ra), dn_mul_nn(db_min, D0))),
                     up_add(up_mul_nn(yb, up_mul_nn(r_b, up_div_pos(zjb_hi, dbc_min))),
                            up_mul_nn(yc, up_mul_nn(r_c, zjc_ov_dbc))));
        if (up_add(psi, up_mul_nn(2.0, t_phi)) <= target_lo) { ok = true; break; }
      }
    }

    if (!ok) return false;
  }
  return true;
}

// T1 box check: 0 <= db = vb + eb <= S0 = 4.75, dc >= D0 = 14, wc in [0, V_cap = 8].
bool check_T1_box(double u0, double u1, double vb0, double vb1, double eb0, double eb1,
                  double wc0, double wc1, int k_lo, int k_hi,
                  double V_cap, double D0, double S0, double target_lo) noexcept {
  double db0 = dn_add(vb0, eb0);
  if (db0 > S0) return true;
  double db1 = std::min(S0, up_add(vb1, eb1));
  if (k_hi > 0) {
    double two_kh = 2.0 * static_cast<double>(k_hi);
    if (up_sub(two_kh, wc0) < D0 || up_sub(two_kh, vb0) < db0) return true;
  }
  int k_eff = std::max({k_lo,
                        static_cast<int>(std::ceil(dn_mul_nn(0.5, dn_add(D0, wc0)))),
                        static_cast<int>(std::ceil(dn_mul_nn(0.5, dn_add(db0, vb0))))});
  if (k_hi > 0 && k_eff > k_hi) return true;
  double kl = static_cast<double>(k_eff);

  double ya = ya_band_hi(k_eff, u0);
  double yb = up_mul_nn(ya, dec_band_hi(vb0, k_eff, k_hi, 0));
  double yc = up_mul_nn(ya, dec_band_hi(wc0, k_eff, k_hi, 0));
  double dab_mvt = std::min(up_mul_nn(ya, up_mul_nn(0.5, up_add(1.0, dec_band_hi(vb0, k_eff, k_hi, 1)))),
                            dpq_sinc_hi(ya, 0.0, 0.0, vb0, vb1, vb1, db0, db1, k_eff, k_hi));
  double dab_dd = (db0 > 1e-6) ? std::min(dab_mvt, up_div_pos(up_add(ya, yb), db0)) : dab_mvt;
  double dac_dd = up_div_pos(up_add(ya, yc), D0);
  double dbc_min = dn_sub(D0, db1);
  double dbc_dd = up_div_pos(up_add(yb, yc), dbc_min);
  bool c_valid = (wc1 < V_cap - 1e-6) && (wc1 < kl - 0.125);

  // Midpoint m = (a + b)/2 radial bounds via Apollonius:
  double rb_lo = dn_sub(1.0, up_div_pos(std::min(vb1, kl), kl));
  double rm_lo_sq = dn_sub(dn_mul_nn(0.5, dn_add(1.0, dn_mul_nn(rb_lo, rb_lo))),
                           up_div_pos(up_mul_nn(db1, db1), dn_mul_nn(4.0, dn_mul_nn(kl, kl))));
  const bool m_ab_ok = (k_eff >= 5 && rm_lo_sq > 0.0025);
  double rm_lo = m_ab_ok ? dn_sqrt(rm_lo_sq) : 0.0;
  double vm_hi = m_ab_ok ? up_mul_nn(kl, up_sub(1.0, rm_lo)) : kl;
  double vm_lo = dn_mul_nn(0.5, vb0);
  if (k_hi > 0) {
    double kh = static_cast<double>(k_hi);
    double rb_hi = up_sub(1.0, dn_div_pos(std::min(vb0, kh), kh));
    double rm_hi_sq = up_sub(up_mul_nn(0.5, up_add(1.0, up_mul_nn(rb_hi, rb_hi))),
                             dn_div_pos(dn_mul_nn(db0, db0), up_mul_nn(4.0, up_mul_nn(kh, kh))));
    double rm_hi = up_sqrt(std::max(0.0, rm_hi_sq));
    vm_lo = std::max(vm_lo, dn_mul_nn(kh, dn_sub(1.0, rm_hi)));
  }

  double ym_pow = up_mul_nn(ya, dec_band_hi(vm_lo, k_eff, k_hi, 0));
  double ym2 = up_mul_nn(ya, dec_band_hi(vm_lo, k_eff, k_hi, 2));
  double yab_avg = up_mul_nn(0.5, up_add(ya, yb));
  double db1_sq = up_mul_nn(db1, db1);
  double db1_4 = up_mul_nn(db1_sq, db1_sq);

  // 1) Midpoint M1 (z_m on m = (a+b)/2, z_c on c)
  if (m_ab_ok && c_valid && vm_hi < kl - 0.2) {
    double sm_opt = std::max(0.10, (1.0 - 0.5 * (vm_lo + vm_hi) / kl) - 0.5 * (u0 + u1) - 0.5 * (vm_lo + vm_hi));
    const std::array<double, 7> sm_list = {sm_opt, 0.25, 0.45, 0.65, 0.85, 1.2, 1.7};
    for (double sm : sm_list) {
      double wm_hi = up_add(u1, up_add(vm_hi, sm));
      double wm_lo = dn_add(u0, dn_add(vm_lo, sm));
      double rat_hi = up_div_pos(up_mul_nn(kl, wm_hi), dn_sub(kl, vm_hi));
      double rat_lo = (k_hi > 0)
          ? dn_div_pos(dn_mul_nn(static_cast<double>(k_hi), wm_lo), up_sub(static_cast<double>(k_hi), vm_lo))
          : wm_lo;
      double c_lin = std::max({0.0, up_sub(1.0, rat_lo), up_sub(rat_hi, 1.0)});
      double l1_lo = dn_mul_nn(dn_div_pos(static_cast<double>(k_eff - 2), dn_mul_nn(3.0, kl)), rat_lo);
      double l1_hi = (k_hi > 0)
          ? up_mul_nn(up_div_pos(static_cast<double>(k_hi - 2), dn_mul_nn(3.0, static_cast<double>(k_hi))), rat_hi)
          : up_div_pos(rat_hi, 3.0);
      double l1_fac = std::max({up_sub(1.0, l1_lo), up_sub(l1_hi, 1.0), 0.0});
      double zeta_zm_hi = up_add(wm_hi, up_div_pos(db1, 12.0));
      double Cm_tay = up_add(
          up_mul_nn(c_lin, ym_pow),
          up_add(up_mul_nn(0.125, up_mul_nn(db1_sq, up_mul_nn(l1_fac, ym2))),
                 up_add(up_mul_nn(up_div_pos(db1_4, 384.0), ya),
                        up_mul_nn(up_div_pos(up_mul_nn(zeta_zm_hi, db1_4), 1920.0), ya))));
      double Cm = std::min(up_add(up_mul_nn(wm_hi, dab_dd), yab_avg), Cm_tay);
      double dmr_min = dn_sub(D0, up_mul_nn(0.5, db1));
      double dmr_ov_dc = up_add(1.0, up_div_pos(up_mul_nn(0.5, db1), D0));
      double r_mc_ov_dc = up_add(dmr_ov_dc, up_div_pos(wm_hi, D0));
      double zma_hi = midpoint_ray_p_hi(wm_lo, wm_hi, db1, vb0);
      double zma_zmb_hi = midpoint_ray_prod_hi(wm_lo, wm_hi, db1, vb0);
      for (double sc : {0.6, 1.2, 2.0, 2.8, 4.0, 5.5, 7.5, 10.5}) {
        double wc_v = up_add(u1, up_add(wc1, sc));
        double c_mc = chord_lo_band(vm_lo, vm_hi, wc0, wc1, dmr_min, u0, u1, sm, sc, k_eff, k_hi);
        if (c_mc > 0.05) {
          double r3a = ray_dist_rho_hi(wc_v, wc1, 0.0, D0, k_eff);
          double r3b = ray_dist_rho_hi(wc_v, wc1, vb1, dbc_min, k_eff);
          double r_mc_dm = ray_dist_rho_hi(wm_hi, vm_hi, wc1, dmr_min, k_eff);
          double zm_zmc = zx_y_ov_zx_zy_hi(sm, sc, wc0, wc1, dmr_min, c_mc, u0, u1, k_eff, k_hi, up_div_pos(r_mc_dm, c_mc));
          double zc_m_zmc = zx_y_ov_zx_zy_hi(sc, sm, vm_lo, vm_hi, dmr_min, c_mc, u0, u1, k_eff, k_hi,
                                             up_div_pos(up_add(1.0, up_div_pos(wc_v, dmr_min)), c_mc));
          double r3a_cmc = std::min(up_div_pos(r3a, c_mc),
                                    up_mul_nn(dmr_ov_dc, up_add(zc_m_zmc, up_div_pos(up_mul_nn(0.5, db1), dn_mul_nn(c_mc, dmr_min)))));
          double mid_err = up_div_pos(up_add(up_mul_nn(wm_hi, yab_avg), up_mul_nn(0.25, up_mul_nn(db1_sq, dab_dd))), dmr_min);
          double p_m_Rc = up_mul_nn(
              up_add(up_mul_nn(up_add(Cm, mid_err), r3a_cmc), up_mul_nn(zm_zmc, up_mul_nn(r3a, yc))),
              up_mul_nn(r3b, up_div_pos(wc_v, sc)));
          double phi_c = up_add(up_mul_nn(r3a, dab_dd), up_mul_nn(up_div_pos(wc_v, D0), dbc_dd));
          double p_c_Rm = up_mul_nn(phi_c, up_mul_nn(up_div_pos(zma_zmb_hi, sm), zm_zmc));
          double psi = up_add(Cm, up_add(up_mul_nn(up_div_pos(wc_v, D0), up_mul_nn(zma_hi, dab_dd)),
                                         up_mul_nn(r_mc_ov_dc, up_mul_nn(wc_v, dbc_dd))));
          if (up_add(psi, up_add(p_m_Rc, p_c_Rm)) <= target_lo) return true;
        }
      }
    }
  }

  // 2) 2-RAY on (a, b) (valid for all wc, even !c_valid!)
  if (db0 > 0.12 && vb1 < kl - 0.2) {
    double db_diff_sq = dn_mul_nn(eb0, dn_add(dn_mul_nn(2.0, vb0), eb0));
    constexpr std::array<std::pair<double, double>, 16> pairs = {{
        {0.3, 0.3}, {0.5, 0.35}, {0.5, 0.5}, {0.7, 0.7}, {0.9, 0.9}, {1.0, 1.1},
        {1.2, 1.3}, {1.5, 1.5}, {0.5, 1.1}, {0.7, 1.6}, {0.6, 2.2}, {0.8, 2.6},
        {0.6, 3.8}, {0.5, 4.8}, {0.9, 1.3}, {1.1, 0.4}}};
    for (auto [sa, sb] : pairs) {
      double wa = up_add(u1, sa);
      double wb = up_add(u1, up_add(vb1, sb));
      double sc_ab = 1.0;
      if (k_hi > 0) {
        double kh = static_cast<double>(k_hi);
        sc_ab = dn_mul_nn(dn_add(1.0, dn_div_pos(dn_add(u0, sa), kh)),
                          dn_div_pos(dn_add(1.0, dn_div_pos(dn_add(u0, sb), kh)),
                                     up_sub(1.0, dn_div_pos(vb0, kh))));
      }
      double ds_ab = dn_abs_diff(sa, sb);
      double z12_ray = dn_sqrt(dn_add(dn_mul_nn(ds_ab, ds_ab),
                                      dn_mul_nn(sc_ab, db_diff_sq)));
      double z12_tri = dn_sub(db0, up_add(wa, wb));
      double z12 = std::max(z12_ray, z12_tri);
      if (z12 > 0.05) {
        double z1b = std::min(up_add(db1, wa),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, up_div_pos(wa, kl)), db1_sq),
                           up_mul_nn(wa, up_add(up_mul_nn(2.0, vb1), up_add(u1, sa))))));
        double beta_hi = up_div_pos(wb, dn_sub(kl, vb1));
        double z2a = std::min(up_add(db1, wb),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, beta_hi), db1_sq),
                           up_mul_nn(up_mul_nn(kl, beta_hi), std::max(0.0, up_sub(up_add(u1, sb), vb0))))));
        // Careful! In zx_y_ov_zx_zy_hi, denominator is (c_xy * D_min)^2 = |z_x - z_y|^2!
        // Since D_min = db0, passing c_xy = dn_div_pos(z12, db0) gives c_xy * db0 <= z12 (exact lower bound on |z1 - z2|!).
        double c12_r = dn_div_pos(z12, db0);
        double z1b_12 = zx_y_ov_zx_zy_hi(sa, sb, vb0, vb1, db0, c12_r, u0, u1, k_eff, k_hi, up_div_pos(z1b, z12));
        double z2a_12 = zx_y_ov_zx_zy_hi(sb, sa, 0.0, 0.0, db0, c12_r, u0, u1, k_eff, k_hi, up_div_pos(z2a, z12));
        double r1c = c_valid ? ray_dist_rho_hi(wa, 0.0, wc1, D0, k_eff) : up_add(1.0, up_div_pos(wa, D0));
        double r2c = c_valid ? ray_dist_rho_hi(wb, vb1, wc1, dbc_min, k_eff) : up_add(1.0, up_div_pos(wb, dbc_min));
        double z2c_dc = std::min(up_add(1.0, up_div_pos(up_add(db1, wb), D0)),
                                 up_mul_nn(r2c, up_add(1.0, up_div_pos(db1, D0))));
        double z1c_dbc = std::min(up_add(1.0, up_div_pos(up_add(db1, wa), dbc_min)),
                                  up_mul_nn(r1c, up_add(1.0, up_div_pos(db1, dbc_min))));
        double ab_z1 = std::min({up_add(yb, up_mul_nn(wa, dab_dd)), up_add(ya, up_mul_nn(z1b, dab_dd)),
                                 pq_cancel_pyth_hi(ya, yb, vb0, vb1, db0, db1, dab_dd, u0, u1, sa, -1.0, false, k_eff, k_hi)});
        double ba_z2 = std::min({up_add(ya, up_mul_nn(wb, dab_dd)), up_add(yb, up_mul_nn(z2a, dab_dd)),
                                 pq_cancel_pyth_hi(ya, yb, vb0, vb1, db0, db1, dab_dd, u0, u1, sb, +1.0, true, k_eff, k_hi)});
        double phi2_z1c = std::min({
            up_add(up_mul_nn(wb, up_mul_nn(z1c_dbc, dab_dd)), up_mul_nn(up_mul_nn(r2c, r1c), up_add(ya, yc))),
            up_mul_nn(up_add(up_mul_nn(z2a, dab_dd), up_mul_nn(r2c, up_add(yb, yc))), r1c),
            up_add(up_mul_nn(ba_z2, z1c_dbc),
                   up_add(up_mul_nn(up_div_pos(z2a, dbc_min), up_mul_nn(r1c, ya)),
                          up_mul_nn(up_mul_nn(r2c, r1c), yc)))});
        double phi1_z2c = std::min({
            up_add(up_mul_nn(wa, up_mul_nn(z2c_dc, dab_dd)), up_mul_nn(up_mul_nn(r1c, r2c), up_add(yb, yc))),
            up_mul_nn(up_add(up_mul_nn(z1b, up_mul_nn(up_div_pos(D0, dbc_min), dab_dd)),
                             up_mul_nn(r1c, up_add(ya, yc))), r2c),
            up_add(up_mul_nn(ab_z1, z2c_dc),
                   up_add(up_mul_nn(up_div_pos(z1b, dbc_min), up_mul_nn(z2c_dc, yb)),
                          up_mul_nn(up_mul_nn(r1c, r2c), yc)))});
        double p2_R1 = up_mul_nn(phi2_z1c, up_mul_nn(up_div_pos(wa, sa), z1b_12));
        double p1_R2 = up_mul_nn(phi1_z2c, up_mul_nn(up_div_pos(wb, sb), z2a_12));
        double psi12_ab = up_add(ab_z1, up_add(up_mul_nn(z2c_dc, up_mul_nn(wa, dab_dd)),
                                               up_mul_nn(up_mul_nn(r1c, r2c), up_add(yb, yc))));
        double psi12_c = up_add(yc, up_add(up_mul_nn(wa, dac_dd),
                                up_mul_nn(wb, up_add(up_mul_nn(up_div_pos(wa, db0), dac_dd),
                                                     up_mul_nn(up_div_pos(z1b, db0), dbc_dd)))));
        double psi12_lag = up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db0), up_div_pos(z2a, D0))),
                           up_add(up_mul_nn(yb, up_mul_nn(up_div_pos(z1b, db0), up_div_pos(wb, dbc_min))),
                                  up_mul_nn(yc, up_mul_nn(r1c, r2c))));
        if (up_add(std::min({psi12_ab, psi12_c, psi12_lag}), up_add(p2_R1, p1_R2)) <= target_lo) return true;
      }
    }
  }

  // 3) 2-RAY on (a, c)
  if (c_valid) {
    constexpr std::array<std::pair<double, double>, 5> ac_list = {
        {{0.4, 0.6}, {0.8, 1.0}, {1.4, 1.6}, {0.5, 1.8}, {0.6, 2.8}}};
    for (auto [sa, sc] : ac_list) {
      double wa = up_add(u1, sa);
      double wc_v = up_add(u1, up_add(wc1, sc));
      double c13 = chord_lo_band(0.0, 0.0, wc0, wc1, D0, u0, u1, sa, sc, k_eff, k_hi);
      if (c13 > 0.05) {
        double r1c = ray_dist_rho_hi(wa, 0.0, wc1, D0, k_eff);
        double r3a = ray_dist_rho_hi(wc_v, wc1, 0.0, D0, k_eff);
        double r3b = ray_dist_rho_hi(wc_v, wc1, vb1, dbc_min, k_eff);
        double z1c_13 = zx_y_ov_zx_zy_hi(sa, sc, wc0, wc1, D0, c13, u0, u1, k_eff, k_hi, up_div_pos(r1c, c13));
        double z3a_13 = zx_y_ov_zx_zy_hi(sc, sa, 0.0, 0.0, D0, c13, u0, u1, k_eff, k_hi, up_div_pos(r3a, c13));
        double z1b = std::min(up_add(db1, wa),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, up_div_pos(wa, kl)), db1_sq),
                           up_mul_nn(wa, up_add(up_mul_nn(2.0, vb1), up_add(u1, sa))))));
        double ab_z1 = std::min(up_add(yb, up_mul_nn(wa, dab_dd)), up_add(ya, up_mul_nn(z1b, dab_dd)));
        double c0_bnd = up_add(ab_z1, up_mul_nn(wc_v, up_add(up_mul_nn(up_div_pos(wa, D0), dab_dd),
                                                             up_mul_nn(r1c, dbc_dd))));
        double c1_R1 = up_mul_nn(
            up_mul_nn(up_div_pos(wa, sa), z1c_13),
            up_add(up_mul_nn(r3b, up_mul_nn(z1b, dab_dd)),
                   up_mul_nn(up_div_pos(wc_v, dbc_min), up_mul_nn(z1b, dac_dd))));
        double c3_R3 = up_mul_nn(
            up_mul_nn(up_div_pos(wc_v, sc), z3a_13),
            up_add(up_mul_nn(wa, up_mul_nn(up_add(1.0, up_div_pos(up_add(db1, wc_v), D0)), dab_dd)),
                   up_mul_nn(up_mul_nn(r1c, r3b), up_add(yb, yc))));
        if (up_add(c0_bnd, up_add(c1_R1, c3_R3)) <= target_lo) return true;
      }
    }
  }

  // 4) 3-RAY on (a, b, c)
  if (db0 > 0.12 && vb1 < kl - 0.2 && c_valid) {
    double db_diff_sq = dn_mul_nn(eb0, dn_add(dn_mul_nn(2.0, vb0), eb0));
    constexpr std::array<std::array<double, 3>, 10> triples = {{
        {0.4, 0.4, 0.8}, {0.6, 0.5, 1.4}, {0.8, 0.6, 2.2}, {0.5, 1.2, 2.5}, {0.6, 0.6, 2.8},
        {0.8, 0.8, 2.6}, {0.8, 0.8, 3.6}, {0.6, 0.6, 0.8}, {1.0, 1.0, 1.4}, {1.5, 1.5, 2.2}}};
    for (auto [sa, sb, sc] : triples) {
      double wa = up_add(u1, sa);
      double wb = up_add(u1, up_add(vb1, sb));
      double wc = up_add(u1, up_add(wc1, sc));
      double sc_ab = 1.0;
      if (k_hi > 0) {
        double kh = static_cast<double>(k_hi);
        sc_ab = dn_mul_nn(dn_add(1.0, dn_div_pos(dn_add(u0, sa), kh)),
                          dn_div_pos(dn_add(1.0, dn_div_pos(dn_add(u0, sb), kh)),
                                     up_sub(1.0, dn_div_pos(vb0, kh))));
      }
      double ds_ab = dn_abs_diff(sa, sb);
      double z12 = std::max(dn_sqrt(dn_add(dn_mul_nn(ds_ab, ds_ab),
                                           dn_mul_nn(sc_ab, db_diff_sq))),
                            dn_sub(db0, up_add(wa, wb)));
      double c13 = chord_lo_band(0.0, 0.0, wc0, wc1, D0, u0, u1, sa, sc, k_eff, k_hi);
      double c23 = chord_lo_band(vb0, vb1, wc0, wc1, dbc_min, u0, u1, sb, sc, k_eff, k_hi);
      if (z12 > 0.05 && c13 > 0.05 && c23 > 0.05) {
        double z1b = std::min(up_add(db1, wa),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, up_div_pos(wa, kl)), db1_sq),
                           up_mul_nn(wa, up_add(up_mul_nn(2.0, vb1), up_add(u1, sa))))));
        double beta_hi = up_div_pos(wb, dn_sub(kl, vb1));
        double z2a = std::min(up_add(db1, wb),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, beta_hi), db1_sq),
                           up_mul_nn(up_mul_nn(kl, beta_hi), std::max(0.0, up_sub(up_add(u1, sb), vb0))))));
        double c12_r = dn_div_pos(z12, db0);
        double z1b_12 = zx_y_ov_zx_zy_hi(sa, sb, vb0, vb1, db0, c12_r, u0, u1, k_eff, k_hi, up_div_pos(z1b, z12));
        double z2a_12 = zx_y_ov_zx_zy_hi(sb, sa, 0.0, 0.0, db0, c12_r, u0, u1, k_eff, k_hi, up_div_pos(z2a, z12));
        double r1c = ray_dist_rho_hi(wa, 0.0, wc1, D0, k_eff);
        double r2c = ray_dist_rho_hi(wb, vb1, wc1, dbc_min, k_eff);
        double r3a = ray_dist_rho_hi(wc, wc1, 0.0, D0, k_eff);
        double r3b = ray_dist_rho_hi(wc, wc1, vb1, dbc_min, k_eff);
        double z1c_13 = zx_y_ov_zx_zy_hi(sa, sc, wc0, wc1, D0, c13, u0, u1, k_eff, k_hi, up_div_pos(r1c, c13));
        double z2c_23 = zx_y_ov_zx_zy_hi(sb, sc, wc0, wc1, dbc_min, c23, u0, u1, k_eff, k_hi, up_div_pos(r2c, c23));
        double z3a_13 = zx_y_ov_zx_zy_hi(sc, sa, 0.0, 0.0, D0, c13, u0, u1, k_eff, k_hi, up_div_pos(r3a, c13));
        double z3b_23 = zx_y_ov_zx_zy_hi(sc, sb, vb0, vb1, dbc_min, c23, u0, u1, k_eff, k_hi, up_div_pos(r3b, c23));
        double z2c_dc = up_add(1.0, up_div_pos(up_add(db1, wb), D0));
        double ab_z1 = std::min({up_add(yb, up_mul_nn(wa, dab_dd)), up_add(ya, up_mul_nn(z1b, dab_dd)),
                                 pq_cancel_pyth_hi(ya, yb, vb0, vb1, db0, db1, dab_dd, u0, u1, sa, -1.0, false, k_eff, k_hi)});
        double ba_z2 = std::min({up_add(ya, up_mul_nn(wb, dab_dd)), up_add(yb, up_mul_nn(z2a, dab_dd)),
                                 pq_cancel_pyth_hi(ya, yb, vb0, vb1, db0, db1, dab_dd, u0, u1, sb, +1.0, true, k_eff, k_hi)});
        double psi23 = std::min(
            up_add(ba_z2, up_mul_nn(wc, up_add(up_mul_nn(up_div_pos(wb, dbc_min), dab_dd),
                                               up_mul_nn(r2c, dac_dd)))),
            up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(z2a, db0), r3a)),
                   up_add(up_mul_nn(yb, up_mul_nn(up_div_pos(wb, db0), r3b)),
                          up_mul_nn(yc, up_mul_nn(z2c_dc, up_div_pos(wc, dbc_min))))));
        double psi13 = std::min(
            up_add(ab_z1, up_mul_nn(wc, up_add(up_mul_nn(up_div_pos(wa, D0), dab_dd),
                                               up_mul_nn(r1c, dbc_dd)))),
            up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db0), r3a)),
                   up_add(up_mul_nn(yb, up_mul_nn(up_div_pos(z1b, db0), r3b)),
                          up_mul_nn(yc, up_mul_nn(r1c, up_div_pos(wc, dbc_min))))));
        double psi12 = std::min(
            up_add(yc, up_add(up_mul_nn(wa, dac_dd),
                              up_mul_nn(wb, up_add(up_mul_nn(up_div_pos(wa, db0), dac_dd),
                                                   up_mul_nn(up_div_pos(z1b, db0), dbc_dd))))),
            up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db0), up_div_pos(z2a, D0))),
                   up_add(up_mul_nn(yb, up_mul_nn(up_div_pos(z1b, db0), up_div_pos(wb, dbc_min))),
                          up_mul_nn(yc, up_mul_nn(r1c, r2c)))));
        double R1 = up_mul_nn(up_div_pos(wa, sa), up_mul_nn(z1b_12, z1c_13));
        double R2 = up_mul_nn(up_div_pos(wb, sb), up_mul_nn(z2a_12, z2c_23));
        double R3 = up_mul_nn(up_div_pos(wc, sc), up_mul_nn(z3a_13, z3b_23));
        if (up_add(up_mul_nn(psi23, R1), up_add(up_mul_nn(psi13, R2), up_mul_nn(psi12, R3))) <= target_lo) {
          return true;
        }
      }
    }
  }

  // 5) MSYM around m = (a + b)/2 (valid for ALL wc, even !c_valid!)
  if (m_ab_ok && vm_hi < kl - 0.2) {
    for (double sm : {0.4, 0.75, 1.2, 1.8}) {
      for (double tau : {0.45, 0.85, 1.4, 2.1}) {
        double wm_hi = up_add(u1, up_add(vm_hi, sm));
        double wm_lo = dn_add(u0, dn_add(vm_lo, sm));
        double wjm_hi = up_hypot(wm_hi, tau);
        double wjm_sq = up_add(up_mul_nn(wm_hi, wm_hi), up_mul_nn(tau, tau));
        double kl_m_vh = dn_sub(kl, vm_hi);
        double kl_m_vl = dn_sub(kl, vm_lo);
        double r_hi = up_div_pos(up_mul_nn(kl, wm_hi), kl_m_vh);
        double r_lo = dn_div_pos(dn_mul_nn(kl, wm_lo), up_sub(kl, vm_lo));
        double t_hi_s = up_div_pos(up_mul_nn(kl, tau), kl_m_vh);
        double t_lo_s = up_div_pos(up_mul_nn(kl, tau), kl_m_vl);
        double c_lin = std::max({
            up_hypot(std::max(up_sub(wm_hi, 1.0), up_sub(1.0, wm_lo)), tau),
            up_hypot(std::max(up_sub(r_hi, 1.0), up_sub(1.0, r_lo)), std::max(t_hi_s, t_lo_s))});
        double k23 = dn_div_pos(static_cast<double>(k_eff - 2), dn_mul_nn(3.0, kl));
        double l1_ms = std::max({
            up_hypot(std::max(up_sub(up_div_pos(wm_hi, 3.0), 1.0), up_sub(1.0, dn_div_pos(wm_lo, 3.0))),
                     up_div_pos(tau, 3.0)),
            up_hypot(std::max(up_sub(up_div_pos(r_hi, 3.0), 1.0), up_sub(1.0, dn_mul_nn(k23, r_lo))),
                     up_div_pos(std::max(t_hi_s, t_lo_s), 3.0))});
        double zeta_zj_hi = up_add(wjm_hi, up_div_pos(db1, 12.0));
        double Cj_tay = up_add(
            up_mul_nn(c_lin, ym_pow),
            up_add(up_mul_nn(0.125, up_mul_nn(db1_sq, up_mul_nn(l1_ms, ym2))),
                   up_add(up_mul_nn(up_div_pos(db1_4, 384.0), ya),
                          up_mul_nn(up_div_pos(up_mul_nn(zeta_zj_hi, db1_4), 1920.0), ya))));
        double Cj = std::min(up_add(up_mul_nn(wjm_hi, dab_dd), yab_avg), Cj_tay);
        double dmr_ov_dc = up_add(1.0, up_div_pos(up_mul_nn(0.5, db1), D0));
        double zjr_ov_dc = up_add(dmr_ov_dc, up_div_pos(wjm_hi, D0));
        double zjr_ov_dbc = up_div_pos(up_add(D0, up_add(up_mul_nn(0.5, db1), wjm_hi)), dbc_min);
        double mid_err = up_div_pos(up_add(up_mul_nn(wjm_hi, yab_avg),
                                           up_mul_nn(0.25, up_mul_nn(db1_sq, dab_dd))), D0);
        double phi_zjr = up_mul_nn(
            up_add(up_mul_nn(dmr_ov_dc, Cj), up_add(mid_err, up_mul_nn(zjr_ov_dc, yc))),
            zjr_ov_dbc);
        double h_sq = up_add(wjm_sq, up_mul_nn(0.25, db1_sq));
        double two_phi_Rj = up_mul_nn(2.0, up_mul_nn(phi_zjr,
                            up_div_pos(h_sq, dn_mul_nn(2.0, dn_mul_nn(sm, tau)))));
        double psi_s = up_add(
            up_mul_nn(up_mul_nn(zjr_ov_dc, zjr_ov_dbc), yc),
            up_add(up_mul_nn(up_div_pos(up_add(up_mul_nn(wjm_sq, dmr_ov_dc),
                             up_mul_nn(up_mul_nn(0.25, db1_sq), up_add(up_div_pos(wjm_hi, D0), zjr_ov_dc))),
                             dbc_min), dab_dd),
                   up_mul_nn(up_div_pos(up_add(up_mul_nn(2.0, up_mul_nn(dmr_ov_dc, wm_hi)),
                                               up_div_pos(h_sq, D0)), dbc_min), yab_avg)));
        if (up_add(psi_s, two_phi_Rj) <= target_lo) return true;
      }
    }
  }
  return false;
}

// T2 box check: 0 <= dbc = dv + ebc <= S0 = 4.75, dc >= D0 = 14, vx = min(vb, vc) in [0, V0 = 6.5].
bool check_T2_box(double u0, double u1, double vx0, double vx1, double dv0, double dv1,
                  double ebc0, double ebc1, int k_lo, int k_hi,
                  double D0, double S0, double target_lo) noexcept {
  double dbc0 = dn_add(dv0, ebc0);
  if (dbc0 > S0) return true;
  double dbc1 = std::min(S0, up_add(dv1, ebc1));
  double vy0 = dn_add(vx0, dv0);
  double vy1 = up_add(vx1, dv1);
  double db_min = dn_sub(D0, dbc1);
  if (k_hi > 0) {
    double two_kh = 2.0 * static_cast<double>(k_hi);
    if (up_sub(two_kh, vy0) < db_min || (up_sub(two_kh, vx0) < D0 && up_sub(two_kh, vy0) < D0)) return true;
  }
  int k_eff = std::max(k_lo, static_cast<int>(std::ceil(dn_mul_nn(0.5, dn_add(db_min, vy0)))));
  if (k_hi > 0 && k_eff > k_hi) return true;
  double kl = static_cast<double>(k_eff);

  double ya = ya_band_hi(k_eff, u0);
  double yx = up_mul_nn(ya, dec_band_hi(vx0, k_eff, k_hi, 0));
  double yy = up_mul_nn(ya, dec_band_hi(vy0, k_eff, k_hi, 0));
  double ypq_avg = up_mul_nn(0.5, up_add(yx, yy));
  double dbc_mvt = std::min(up_mul_nn(ya, up_mul_nn(0.5, up_add(dec_band_hi(vx0, k_eff, k_hi, 1),
                                                                dec_band_hi(vy0, k_eff, k_hi, 1)))),
                            dpq_sinc_hi(ya, vx0, vx1, vy0, vy1, dv1, dbc0, dbc1, k_eff, k_hi));
  double dbc_dd = (dbc0 > 1e-6) ? std::min(dbc_mvt, up_div_pos(up_add(yx, yy), dbc0)) : dbc_mvt;

  double rx_lo = dn_sub(1.0, up_div_pos(std::min(vx1, kl), kl));
  double ry_lo = dn_sub(1.0, up_div_pos(std::min(vy1, kl), kl));
  double dbc1_sq = up_mul_nn(dbc1, dbc1);
  double dbc1_4 = up_mul_nn(dbc1_sq, dbc1_sq);
  double rm_lo_sq = dn_sub(dn_mul_nn(0.5, dn_add(dn_mul_nn(rx_lo, rx_lo), dn_mul_nn(ry_lo, ry_lo))),
                           up_div_pos(dbc1_sq, dn_mul_nn(4.0, dn_mul_nn(kl, kl))));
  double dmr_sq_lo = dn_sub(dn_mul_nn(0.5, dn_add(dn_mul_nn(db_min, db_min),
                                                  dn_mul_nn(D0, D0))),
                            up_mul_nn(0.25, dbc1_sq));
  const bool m_bc_ok = (k_eff >= 5 && rm_lo_sq > 0.0025 && dmr_sq_lo > 0.01);
  double rm_lo = m_bc_ok ? dn_sqrt(rm_lo_sq) : 0.0;
  double vm_hi = m_bc_ok ? up_mul_nn(kl, up_sub(1.0, rm_lo)) : kl;
  double vm_lo = dn_mul_nn(0.5, dn_add(vx0, vy0));
  if (k_hi > 0) {
    double kh = static_cast<double>(k_hi);
    double rx_hi = up_sub(1.0, dn_div_pos(std::min(vx0, kh), kh));
    double ry_hi = up_sub(1.0, dn_div_pos(std::min(vy0, kh), kh));
    double rm_hi_sq = up_sub(up_mul_nn(0.5, up_add(up_mul_nn(rx_hi, rx_hi), up_mul_nn(ry_hi, ry_hi))),
                             dn_div_pos(dn_mul_nn(dbc0, dbc0), up_mul_nn(4.0, up_mul_nn(kh, kh))));
    vm_lo = std::max(vm_lo, dn_mul_nn(kh, dn_sub(1.0, up_sqrt(std::max(0.0, rm_hi_sq)))));
  }

  double ym_pow = up_mul_nn(ya, dec_band_hi(vm_lo, k_eff, k_hi, 0));
  double ym2 = up_mul_nn(ya, dec_band_hi(vm_lo, k_eff, k_hi, 2));
  double yx4 = up_mul_nn(ya, dec_band_hi(vx0, k_eff, k_hi, 4));
  double yx5 = up_mul_nn(ya, dec_band_hi(vx0, k_eff, k_hi, 5));
  double dmr_min = m_bc_ok ? dn_sqrt(dmr_sq_lo) : 0.0;

  // 1) M1 on m = (b + c)/2 and a
  if (m_bc_ok && vm_hi < kl - 0.2) {
    double sm_opt = std::max(0.10, (1.0 - 0.5 * (vm_lo + vm_hi) / kl) - 0.5 * (u0 + u1) - 0.5 * (vm_lo + vm_hi));
    for (double sm : {sm_opt, 0.25, 0.45, 0.65, 0.85, 1.2, 1.7}) {
      double wm_hi = up_add(u1, up_add(vm_hi, sm));
      double wm_lo = dn_add(u0, dn_add(vm_lo, sm));
      double rat_hi = up_div_pos(up_mul_nn(kl, wm_hi), dn_sub(kl, vm_hi));
      double rat_lo = (k_hi > 0)
          ? dn_div_pos(dn_mul_nn(static_cast<double>(k_hi), wm_lo), up_sub(static_cast<double>(k_hi), vm_lo))
          : wm_lo;
      double c_lin = std::max({up_sub(1.0, rat_lo), up_sub(rat_hi, 1.0), 0.0});
      double l1_lo = dn_mul_nn(dn_div_pos(static_cast<double>(k_eff - 2), dn_mul_nn(3.0, kl)), rat_lo);
      double l1_hi = (k_hi > 0)
          ? up_mul_nn(up_div_pos(static_cast<double>(k_hi - 2), dn_mul_nn(3.0, static_cast<double>(k_hi))), rat_hi)
          : up_div_pos(rat_hi, 3.0);
      double l1_fac = std::max({up_sub(1.0, l1_lo), up_sub(l1_hi, 1.0), 0.0});
      double zeta_zm_hi = up_add(wm_hi, up_div_pos(dbc1, 12.0));
      double Cm_tay = up_add(
          up_mul_nn(c_lin, ym_pow),
          up_add(up_mul_nn(0.125, up_mul_nn(dbc1_sq, up_mul_nn(l1_fac, ym2))),
                 up_add(up_mul_nn(up_div_pos(dbc1_4, 384.0), yx4),
                        up_mul_nn(up_div_pos(up_mul_nn(zeta_zm_hi, dbc1_4), 1920.0), yx5))));
      double Cm = std::min(up_add(up_mul_nn(wm_hi, dbc_dd), ypq_avg), Cm_tay);
      double zmx_hi = midpoint_ray_p_hi(wm_lo, wm_hi, dbc1, dv0);
      double zmb_zmc_hi = midpoint_ray_prod_hi(wm_lo, wm_hi, dbc1, dv0);
      for (double sa : {0.5, 0.9, 1.4, 2.0, 2.7}) {
        double wa = up_add(u1, sa);
        double c_ma = chord_lo_band(0.0, 0.0, vm_lo, vm_hi, dmr_min, u0, u1, sa, sm, k_eff, k_hi);
        if (c_ma > 0.05) {
          // Order {b, c} = {r_near, r_far} by distance from a = rho: |r_far - a| = (rho/k)*dc >= (rho/k)*D0
          // and |r_near - a| = (rho/k)*db >= (rho/k)*db_min, while both radial dampings satisfy v <= vy1.
          // Monotonicity of ray_dist_rho_hi in vy1 and D_min bounds (|z_a - b|/|a - b|)*(|z_a - c|/|a - c|)
          // by r1_near * r1_far across either ordering of {x, y}.
          double r1_near = ray_dist_rho_hi(wa, 0.0, vy1, db_min, k_eff);
          double r1_far = ray_dist_rho_hi(wa, 0.0, vy1, D0, k_eff);
          double r_ma_dm = ray_dist_rho_hi(wm_hi, vm_hi, 0.0, dmr_min, k_eff);
          double zm_zma = zx_y_ov_zx_zy_hi(sm, sa, 0.0, 0.0, dmr_min, c_ma, u0, u1, k_eff, k_hi, up_div_pos(r_ma_dm, c_ma));
          double za_m_zma = zx_y_ov_zx_zy_hi(sa, sm, vm_lo, vm_hi, dmr_min, c_ma, u0, u1, k_eff, k_hi,
                                             up_div_pos(up_add(1.0, up_div_pos(wa, dmr_min)), c_ma));
          // Midpoint interpolation identity centered at m = (b + c)/2:
          // L_{bc}(a) = (b^k + c^k)/2 + (a - m)*D_k(b, c) and (a - b)(a - c) = (a - m)^2 - ((c - b)/2)^2,
          // with |a - b|*|a - c| = (rho/k)^2 * db * dc >= (rho/k)^2 * db_min * D0 and |a - m|/|a - c| <= dmr_ov_dc_max.
          double dmr_ov_dc_max = up_add(1.0, up_div_pos(up_mul_nn(0.5, dbc1), D0));
          double r1far_cma = std::min(up_div_pos(r1_far, c_ma),
              up_mul_nn(dmr_ov_dc_max, up_add(za_m_zma, up_div_pos(up_mul_nn(0.5, dbc1), dn_mul_nn(c_ma, dmr_min)))));
          double mid_err = up_div_pos(up_add(up_mul_nn(wm_hi, ypq_avg), up_mul_nn(0.25, up_mul_nn(dbc1_sq, dbc_dd))), dmr_min);
          double p_m_Ra = up_mul_nn(
              up_add(up_mul_nn(up_add(Cm, mid_err), r1far_cma), up_mul_nn(zm_zma, up_mul_nn(r1_far, ya))),
              up_mul_nn(r1_near, up_div_pos(wa, sa)));
          // Expanding Phi_k(z_a) = [a, r_near, r_far; (zeta - z_a)*zeta^k] via (zeta - z_a) = (zeta - r_far) + (r_far - z_a)
          // gives Phi_k(z_a) = ((r_far - z_a)*D_k(b, c) - (a - z_a)*D_k(a, r_near)) / (r_far - a).
          // Since |r_far - z_a|/|r_far - a| <= r1_far, |r_far - a| >= (rho/k)*D0, |a - r_near| >= (rho/k)*db_min,
          // and |r_near|^k <= max(|x|^k, |y|^k) <= yx, dividing |Phi_k(z_a)| by (k/rho) gives phi_a
          // (already incorporating rho^k via ya, yx, and dbc_dd).
          double phi_a = up_add(up_mul_nn(r1_far, dbc_dd),
                                up_mul_nn(up_div_pos(wa, db_min), up_div_pos(up_add(ya, yx), D0)));
          double p_a_Rm = up_mul_nn(phi_a, up_mul_nn(up_div_pos(zmb_zmc_hi, sm), zm_zma));
          // Exact Newton split on (x, y, a) via (zeta - z_a) = (zeta - a) + (a - z_a):
          // Psi_k(z_a, z_m) = [x, y; (zeta - z_m)*zeta^k] + (a - z_a)*Phi_k(z_m),
          // with Phi_k(z_m) = ((x - z_m)*D_k(x, y) - (a - z_m)*D_k(a, y)) / (x - a) and |x - a|*|y - a| >= (rho/k)^2*db_min*D0.
          double zm_a_ov_D0 = up_add(1.0, up_div_pos(up_add(up_mul_nn(0.5, dbc1), wm_hi), D0));
          double psi = up_add(Cm, up_add(
              up_mul_nn(up_div_pos(wa, db_min), up_mul_nn(zmx_hi, dbc_dd)),
              up_mul_nn(up_mul_nn(zm_a_ov_D0, up_div_pos(wa, db_min)), up_add(ya, yy))));
          if (up_add(psi, up_add(p_m_Ra, p_a_Rm)) <= target_lo) return true;
        }
      }
    }
  }

  // 2) 2-RAY on (a, x) — directly resolves radial pair (vx small, dv >= 0.25, y damped)!
  if (dbc0 > 0.15 && vx1 < kl - 0.2) {
    constexpr std::array<std::pair<double, double>, 6> ax_list = {
        {{0.5, 0.5}, {0.9, 0.9}, {1.5, 1.5}, {0.7, 1.4}, {1.4, 0.7}, {0.8, 2.2}}};
    for (auto [sa, sx] : ax_list) {
      double wa = up_add(u1, sa);
      double wx = up_add(u1, up_add(vx1, sx));
      double c12 = chord_lo_band(0.0, 0.0, vx0, vx1, db_min, u0, u1, sa, sx, k_eff, k_hi);
      if (c12 > 0.05) {
        double r1x = ray_dist_rho_hi(wa, 0.0, vx1, db_min, k_eff);
        double r1y = ray_dist_rho_hi(wa, 0.0, vy1, db_min, k_eff);
        double r2a = ray_dist_rho_hi(wx, vx1, 0.0, db_min, k_eff);
        double z1x_12 = zx_y_ov_zx_zy_hi(sa, sx, vx0, vx1, db_min, c12, u0, u1, k_eff, k_hi, up_div_pos(r1x, c12));
        double z2a_12 = zx_y_ov_zx_zy_hi(sx, sa, 0.0, 0.0, db_min, c12, u0, u1, k_eff, k_hi, up_div_pos(r2a, c12));
        double bx_hi = up_div_pos(wx, dn_sub(kl, vx1));
        double z2y = std::min(up_add(dbc1, wx),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, bx_hi), dbc1_sq),
                           up_mul_nn(up_mul_nn(kl, bx_hi),
                                     std::max(0.0, up_sub(up_add(u1, up_add(sx, up_mul_nn(2.0, vy1))), vx0))))));
        double dy_ov_dx = up_add(1.0, up_div_pos(dbc1, db_min));
        double z2y_ov_dy = up_div_pos(up_add(dbc1, wx), db_min);
        double psi = up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db_min), r2a)),
                     up_add(up_mul_nn(yx, up_mul_nn(r1x, up_div_pos(wx, dbc0))),
                            up_mul_nn(yy, up_mul_nn(r1y, up_div_pos(z2y, dbc0)))));
        double p2_R1 = up_mul_nn(
            up_add(up_mul_nn(ya, up_mul_nn(r2a, r1y)),
                   up_add(up_mul_nn(yx, up_mul_nn(up_div_pos(wx, dbc0), up_mul_nn(r1y, dy_ov_dx))),
                          up_mul_nn(yy, up_mul_nn(up_div_pos(z2y, dbc0), r1y)))),
            up_mul_nn(up_div_pos(wa, sa), z1x_12));
        double p1_R2 = up_mul_nn(
            up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db_min), z2y_ov_dy)),
                   up_add(up_mul_nn(yx, up_mul_nn(r1x, up_div_pos(z2y, dbc0))),
                          up_mul_nn(yy, up_mul_nn(r1y, up_div_pos(z2y, dbc0))))),
            up_mul_nn(up_div_pos(wx, sx), z2a_12));
        if (up_add(psi, up_add(p2_R1, p1_R2)) <= target_lo) return true;
      }
    }
  }

  // 3) 3-RAY on (a, x, y)
  if (dbc0 > 0.12 && vy1 < kl - 0.2) {
    double dbc_diff_sq = dn_mul_nn(ebc0, dn_add(dn_mul_nn(2.0, dv0), ebc0));
    constexpr std::array<std::array<double, 3>, 7> triples = {{
        {0.8, 0.5, 0.5}, {1.4, 0.7, 0.9}, {1.8, 0.8, 1.0}, {1.2, 0.6, 0.6},
        {0.5, 0.5, 0.5}, {1.0, 1.0, 1.0}, {1.6, 1.6, 1.6}}};
    for (auto [sa, sb, sc] : triples) {
      double wa = up_add(u1, sa);
      double wb = up_add(u1, up_add(vx1, sb));
      double wc = up_add(u1, up_add(vy1, sc));
      double c12 = chord_lo_band(0.0, 0.0, vx0, vx1, db_min, u0, u1, sa, sb, k_eff, k_hi);
      double c13 = chord_lo_band(0.0, 0.0, vy0, vy1, db_min, u0, u1, sa, sc, k_eff, k_hi);
      double sc_xy = 1.0;
      if (k_hi > 0) {
        double kh = static_cast<double>(k_hi);
        sc_xy = dn_mul_nn(dn_div_pos(dn_add(1.0, dn_div_pos(dn_add(u0, sb), kh)), up_sub(1.0, dn_div_pos(vx0, kh))),
                          dn_div_pos(dn_add(1.0, dn_div_pos(dn_add(u0, sc), kh)), up_sub(1.0, dn_div_pos(vy0, kh))));
      }
      double ds_bc = dn_abs_diff(sb, sc);
      double z23 = std::max(dn_sub(dbc0, up_add(wb, wc)),
                            dn_sqrt(dn_add(dn_mul_nn(ds_bc, ds_bc),
                                           dn_mul_nn(sc_xy, dbc_diff_sq))));
      if (c12 > 0.05 && c13 > 0.05 && z23 > 0.05) {
        double r1b = ray_dist_rho_hi(wa, 0.0, vx1, db_min, k_eff);
        double r1c = ray_dist_rho_hi(wa, 0.0, vy1, db_min, k_eff);
        double r2a = ray_dist_rho_hi(wb, vx1, 0.0, db_min, k_eff);
        double r3a = ray_dist_rho_hi(wc, vy1, 0.0, db_min, k_eff);
        double z1x_12 = zx_y_ov_zx_zy_hi(sa, sb, vx0, vx1, db_min, c12, u0, u1, k_eff, k_hi, up_div_pos(r1b, c12));
        double z1y_13 = zx_y_ov_zx_zy_hi(sa, sc, vy0, vy1, db_min, c13, u0, u1, k_eff, k_hi, up_div_pos(r1c, c13));
        double z2a_12 = zx_y_ov_zx_zy_hi(sb, sa, 0.0, 0.0, db_min, c12, u0, u1, k_eff, k_hi, up_div_pos(r2a, c12));
        double z3a_13 = zx_y_ov_zx_zy_hi(sc, sa, 0.0, 0.0, db_min, c13, u0, u1, k_eff, k_hi, up_div_pos(r3a, c13));
        double bx_hi = up_div_pos(wb, dn_sub(kl, vx1));
        double by_hi = up_div_pos(wc, dn_sub(kl, vy1));
        double z2c = std::min(up_add(dbc1, wb),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, bx_hi), dbc1_sq),
                           up_mul_nn(up_mul_nn(kl, bx_hi),
                                     std::max(0.0, up_sub(up_add(u1, up_add(sb, up_mul_nn(2.0, vy1))), vx0))))));
        double z3b = std::min(up_add(dbc1, wc),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, by_hi), dbc1_sq),
                           up_mul_nn(up_mul_nn(kl, by_hi),
                                     std::max(0.0, up_sub(up_add(u1, up_add(sc, up_mul_nn(2.0, vx1))), vy0))))));
        double c23_r = dn_div_pos(z23, dbc0);
        double z2c_23 = zx_y_ov_zx_zy_hi(sb, sc, vy0, vy1, dbc0, c23_r, u0, u1, k_eff, k_hi, up_div_pos(z2c, z23));
        double z3b_23 = zx_y_ov_zx_zy_hi(sc, sb, vx0, vx1, dbc0, c23_r, u0, u1, k_eff, k_hi, up_div_pos(z3b, z23));
        double d_xa_dd = up_div_pos(up_add(ya, yx), db_min);
        double d_ya_dd = up_div_pos(up_add(ya, yy), db_min);
        double psi23_dd = up_add(ya, up_add(up_mul_nn(wb, d_xa_dd),
                          up_mul_nn(wc, up_add(up_mul_nn(up_div_pos(wb, dbc0), d_xa_dd),
                                               up_mul_nn(up_div_pos(z2c, dbc0), d_ya_dd)))));
        double psi23_lag = up_add(up_mul_nn(ya, up_mul_nn(r2a, r3a)),
                           up_add(up_mul_nn(yx, up_mul_nn(up_div_pos(wb, db_min), up_div_pos(z3b, dbc0))),
                                  up_mul_nn(yy, up_mul_nn(up_div_pos(wc, db_min), up_div_pos(z2c, dbc0)))));
        double psi13_dd = up_add(yx, up_add(up_mul_nn(wc, dbc_dd),
                          up_mul_nn(wa, up_add(up_mul_nn(up_div_pos(wc, db_min), dbc_dd),
                                               up_mul_nn(r3a, d_xa_dd)))));
        double psi13_lag = up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db_min), r3a)),
                           up_add(up_mul_nn(yx, up_mul_nn(r1b, up_div_pos(z3b, dbc0))),
                                  up_mul_nn(yy, up_mul_nn(r1c, up_div_pos(wc, dbc0)))));
        double psi12_dd = up_add(yy, up_add(up_mul_nn(wb, dbc_dd),
                          up_mul_nn(wa, up_add(up_mul_nn(up_div_pos(wb, db_min), dbc_dd),
                                               up_mul_nn(r2a, d_ya_dd)))));
        double psi12_lag = up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db_min), r2a)),
                           up_add(up_mul_nn(yx, up_mul_nn(r1b, up_div_pos(wb, dbc0))),
                                  up_mul_nn(yy, up_mul_nn(r1c, up_div_pos(z2c, dbc0)))));
        double R1 = up_mul_nn(up_div_pos(wa, sa), up_mul_nn(z1x_12, z1y_13));
        double R2 = up_mul_nn(up_div_pos(wb, sb), up_mul_nn(z2a_12, z2c_23));
        double R3 = up_mul_nn(up_div_pos(wc, sc), up_mul_nn(z3a_13, z3b_23));
        double env = up_add(up_mul_nn(std::min(psi23_dd, psi23_lag), R1),
                     up_add(up_mul_nn(std::min(psi13_dd, psi13_lag), R2),
                            up_mul_nn(std::min(psi12_dd, psi12_lag), R3)));
        if (env <= target_lo) return true;
      }
    }
  }

  // 4) 2-RAY on (x, y)
  if (dbc0 > 0.12 && vy1 < kl - 0.2) {
    double dbc_diff_sq = dn_mul_nn(ebc0, dn_add(dn_mul_nn(2.0, dv0), ebc0));
    constexpr std::array<std::pair<double, double>, 8> xy_list = {{
        {0.3, 0.3}, {0.5, 0.5}, {0.9, 0.9}, {1.5, 1.5},
        {0.5, 1.2}, {1.2, 0.5}, {0.35, 2.2}, {0.4, 3.2}}};
    for (auto [sx, sy] : xy_list) {
      double wx = up_add(u1, up_add(vx1, sx));
      double wy = up_add(u1, up_add(vy1, sy));
      double sc_xy = 1.0;
      if (k_hi > 0) {
        double kh = static_cast<double>(k_hi);
        sc_xy = dn_mul_nn(dn_div_pos(dn_add(1.0, dn_div_pos(dn_add(u0, sx), kh)), up_sub(1.0, dn_div_pos(vx0, kh))),
                          dn_div_pos(dn_add(1.0, dn_div_pos(dn_add(u0, sy), kh)), up_sub(1.0, dn_div_pos(vy0, kh))));
      }
      double ds_xy = dn_abs_diff(sx, sy);
      double z23 = std::max(dn_sub(dbc0, up_add(wx, wy)),
                            dn_sqrt(dn_add(dn_mul_nn(ds_xy, ds_xy),
                                           dn_mul_nn(sc_xy, dbc_diff_sq))));
      if (z23 > 0.05) {
        double r2a = ray_dist_rho_hi(wx, vx1, 0.0, db_min, k_eff);
        double r3a = ray_dist_rho_hi(wy, vy1, 0.0, db_min, k_eff);
        double bx_hi = up_div_pos(wx, dn_sub(kl, vx1));
        double by_hi = up_div_pos(wy, dn_sub(kl, vy1));
        double z2y = std::min(up_add(dbc1, wx),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, bx_hi), dbc1_sq),
                           up_mul_nn(up_mul_nn(kl, bx_hi),
                                     std::max(0.0, up_sub(up_add(u1, up_add(sx, up_mul_nn(2.0, vy1))), vx0))))));
        double z3x = std::min(up_add(dbc1, wy),
            up_sqrt(up_add(up_mul_nn(up_add(1.0, by_hi), dbc1_sq),
                           up_mul_nn(up_mul_nn(kl, by_hi),
                                     std::max(0.0, up_sub(up_add(u1, up_add(sy, up_mul_nn(2.0, vx1))), vy0))))));
        double c23_r = dn_div_pos(z23, dbc0);
        double z2y_23 = zx_y_ov_zx_zy_hi(sx, sy, vy0, vy1, dbc0, c23_r, u0, u1, k_eff, k_hi, up_div_pos(z2y, z23));
        double z3x_23 = zx_y_ov_zx_zy_hi(sy, sx, vx0, vx1, dbc0, c23_r, u0, u1, k_eff, k_hi, up_div_pos(z3x, z23));
        // Note dy / dx <= 1 + dbc1 / db_min and dx / dy <= 1 + dbc1 / db_min!
        double ratio_xy = up_add(1.0, up_div_pos(dbc1, db_min));
        double p3_R2 = up_mul_nn(
            std::min(up_mul_nn(up_add(up_mul_nn(z3x, dbc_dd), up_mul_nn(r3a, up_add(ya, yy))), r2a),
                     up_mul_nn(up_add(up_mul_nn(wy, up_mul_nn(ratio_xy, dbc_dd)), up_mul_nn(r3a, up_add(ya, yx))), r2a)),
            up_mul_nn(up_div_pos(wx, sx), z2y_23));
        double p2_R3 = up_mul_nn(
            std::min(up_mul_nn(up_add(up_mul_nn(z2y, dbc_dd), up_mul_nn(r2a, up_add(ya, yx))), r3a),
                     up_mul_nn(up_add(up_mul_nn(wx, up_mul_nn(ratio_xy, dbc_dd)), up_mul_nn(r2a, up_add(ya, yy))), r3a)),
            up_mul_nn(up_div_pos(wy, sy), z3x_23));
        double d_xa_dd = up_div_pos(up_add(ya, yx), db_min);
        double d_ya_dd = up_div_pos(up_add(ya, yy), db_min);
        double psi23_a = up_add(ya, up_add(up_mul_nn(wx, d_xa_dd),
                         up_mul_nn(wy, up_add(up_mul_nn(up_div_pos(wx, dbc0), d_xa_dd),
                                              up_mul_nn(up_div_pos(z2y, dbc0), d_ya_dd)))));
        double psi23_lag = up_add(up_mul_nn(ya, up_mul_nn(r2a, r3a)),
                           up_add(up_mul_nn(yx, up_mul_nn(up_div_pos(wx, dbc0), up_div_pos(z3x, db_min))),
                                  up_mul_nn(yy, up_mul_nn(up_div_pos(z2y, dbc0), up_div_pos(wy, db_min)))));
        if (up_add(std::min(psi23_a, psi23_lag), up_add(p3_R2, p2_R3)) <= target_lo) return true;
      }
    }
  }

  // 5) MSYM around m = (b + c)/2
  if (m_bc_ok && vm_hi < kl - 0.2) {
    for (double sm : {0.4, 0.8, 1.4, 2.2}) {
      for (double tau : {0.5, 0.9, 1.5, 2.3}) {
        double wm_hi = up_add(u1, up_add(vm_hi, sm));
        double wm_lo = dn_add(u0, dn_add(vm_lo, sm));
        double wjm_hi = up_hypot(wm_hi, tau);
        double wjm_sq = up_add(up_mul_nn(wm_hi, wm_hi), up_mul_nn(tau, tau));
        double kl_m_vh = dn_sub(kl, vm_hi);
        double kl_m_vl = dn_sub(kl, vm_lo);
        double r_hi = up_div_pos(up_mul_nn(kl, wm_hi), kl_m_vh);
        double r_lo = dn_div_pos(dn_mul_nn(kl, wm_lo), up_sub(kl, vm_lo));
        double t_hi_s = up_div_pos(up_mul_nn(kl, tau), kl_m_vh);
        double t_lo_s = up_div_pos(up_mul_nn(kl, tau), kl_m_vl);
        double c_lin = std::max({
            up_hypot(std::max(up_sub(wm_hi, 1.0), up_sub(1.0, wm_lo)), tau),
            up_hypot(std::max(up_sub(r_hi, 1.0), up_sub(1.0, r_lo)), std::max(t_hi_s, t_lo_s))});
        double k23 = dn_div_pos(static_cast<double>(k_eff - 2), dn_mul_nn(3.0, kl));
        double l1_ms = std::max({
            up_hypot(std::max(up_sub(up_div_pos(wm_hi, 3.0), 1.0), up_sub(1.0, dn_div_pos(wm_lo, 3.0))),
                     up_div_pos(tau, 3.0)),
            up_hypot(std::max(up_sub(up_div_pos(r_hi, 3.0), 1.0), up_sub(1.0, dn_mul_nn(k23, r_lo))),
                     up_div_pos(std::max(t_hi_s, t_lo_s), 3.0))});
        double zeta_zj_hi = up_add(wjm_hi, up_div_pos(dbc1, 12.0));
        double Cj_tay = up_add(
            up_mul_nn(c_lin, ym_pow),
            up_add(up_mul_nn(0.125, up_mul_nn(dbc1_sq, up_mul_nn(l1_ms, ym2))),
                   up_add(up_mul_nn(up_div_pos(dbc1_4, 384.0), yx4),
                          up_mul_nn(up_div_pos(up_mul_nn(zeta_zj_hi, dbc1_4), 1920.0), yx5))));
        double Cj = std::min(up_add(up_mul_nn(wjm_hi, dbc_dd), ypq_avg), Cj_tay);
        // Note |m - a| <= dc + 0.5*dbc1, and db * dc >= db_min * D0!
        double dmr_ov_dc = up_add(1.0, up_div_pos(up_mul_nn(0.5, dbc1), D0));
        double zjr_ov_db = up_div_pos(up_add(D0, up_add(up_mul_nn(0.5, dbc1), wjm_hi)), db_min);
        double zjr_ov_dc = up_add(dmr_ov_dc, up_div_pos(wjm_hi, D0));
        double mid_err = up_div_pos(up_add(up_mul_nn(wjm_hi, ypq_avg),
                                           up_mul_nn(0.25, up_mul_nn(dbc1_sq, dbc_dd))), D0);
        double phi_zjr = up_mul_nn(
            up_add(up_mul_nn(dmr_ov_dc, Cj), up_add(mid_err, up_mul_nn(zjr_ov_dc, ya))),
            zjr_ov_db);
        double h_sq = up_add(wjm_sq, up_mul_nn(0.25, dbc1_sq));
        double two_phi_Rj = up_mul_nn(2.0, up_mul_nn(phi_zjr,
                            up_div_pos(h_sq, dn_mul_nn(2.0, dn_mul_nn(sm, tau)))));
        double psi_s = up_add(
            up_mul_nn(up_mul_nn(zjr_ov_dc, zjr_ov_db), ya),
            up_add(up_mul_nn(up_div_pos(up_add(up_mul_nn(wjm_sq, dmr_ov_dc),
                             up_mul_nn(up_mul_nn(0.25, dbc1_sq), up_add(up_div_pos(wjm_hi, D0), zjr_ov_dc))),
                             db_min), dbc_dd),
                   up_mul_nn(up_div_pos(up_add(up_mul_nn(2.0, up_mul_nn(dmr_ov_dc, wm_hi)),
                                               up_div_pos(h_sq, D0)), db_min), ypq_avg)));
        if (up_add(psi_s, two_phi_Rj) <= target_lo) return true;
      }
    }
  }
  return false;
}

// ---------------------------------------------------------------------------
// PART 2: Compact Regime (0 <= d_b <= d_c <= D0 = 14, k >= 3, u in [0, 28])
//   4D spatial branch-and-bound on (xb, yb, xc, yc) filtering active u_bands,
//   combining:
//     (A) Exact Hermite-Genocchi large-u envelope
//     (B) Outward-rounded 3-node Centered Lagrange (3-RAY & 2-RAY)
//     (C) Outward-rounded 2+1 Divided Difference across all 3 pairings
//     (D) Outward-rounded N=18 Centroid Hermite-Genocchi (rays, rational unit-circle arcs, cube roots)
// ---------------------------------------------------------------------------


// Outward-rounded scalar metric verifier on compact 4D box (3-RAY, 2-RAY, M1, MSYM across all 3 pairings).
// Clears separated and 2+1 boxes at coarse spatial widths in O(1) scalar arithmetic without CIv overhead!
bool metric_compact_box_hi(double u0, double u1,
                           double vb0, double vb1, double vc0, double vc1,
                           double db0, double db1, double dc0, double dc1,
                           double dbc0, double dbc1,
                           int k_lo, int k_hi, double target_lo) noexcept {
  if (k_hi > 0) {
    double two_kh = 2.0 * static_cast<double>(k_hi);
    if (up_sub(two_kh, vc0) < dc0 || up_sub(two_kh, vb0) < db0 || up_sub(up_sub(two_kh, vb0), vc0) < dbc0) return true;
  }
  // Downward-rounded half-sums prevent FE_UPWARD from pushing a fractional lower bound across an integer before std::ceil.
  int k_eff = std::max({k_lo,
                        static_cast<int>(std::ceil(dn_mul_nn(0.5, dn_add(dc0, vc0)))),
                        static_cast<int>(std::ceil(dn_mul_nn(0.5, dn_add(db0, vb0)))),
                        static_cast<int>(std::ceil(dn_mul_nn(0.5, dn_add(dbc0, dn_add(vb0, vc0)))))});
  if (k_hi > 0 && k_eff > k_hi) return true;
  double kl = static_cast<double>(k_eff);

  double ya = ya_band_hi(k_eff, u0);
  double yb = up_mul_nn(ya, dec_band_hi(vb0, k_eff, k_hi, 0));
  double yc = up_mul_nn(ya, dec_band_hi(vc0, k_eff, k_hi, 0));
  double dab_m = std::min(up_mul_nn(ya, up_mul_nn(0.5, up_add(1.0, dec_band_hi(vb0, k_eff, k_hi, 1)))),
                          dpq_sinc_hi(ya, 0.0, 0.0, vb0, vb1, vb1, db0, db1, k_eff, k_hi));
  double dab_dd = (db0 > 1e-6) ? std::min(dab_m, up_div_pos(up_add(ya, yb), db0)) : dab_m;
  double dac_m = std::min(up_mul_nn(ya, up_mul_nn(0.5, up_add(1.0, dec_band_hi(vc0, k_eff, k_hi, 1)))),
                          dpq_sinc_hi(ya, 0.0, 0.0, vc0, vc1, vc1, dc0, dc1, k_eff, k_hi));
  double dac_dd = (dc0 > 1e-6) ? std::min(dac_m, up_div_pos(up_add(ya, yc), dc0)) : dac_m;
  double dv_bc_hi = std::max(up_sub(vc1, vb0), up_sub(vb1, vc0));
  double dbc_m = std::min(up_mul_nn(ya, up_mul_nn(0.5, up_add(dec_band_hi(vb0, k_eff, k_hi, 1),
                                                              dec_band_hi(vc0, k_eff, k_hi, 1)))),
                          dpq_sinc_hi(ya, std::min(vb0, vc0), std::max(vb1, vc1),
                                      std::min(vb0, vc0), std::max(vb1, vc1),
                                      dv_bc_hi, dbc0, dbc1, k_eff, k_hi));
  double dbc_dd = (dbc0 > 1e-6) ? std::min(dbc_m, up_div_pos(up_add(yb, yc), dbc0)) : dbc_m;

  bool b_ok = (vb1 < kl - 0.15);
  bool c_ok = (vc1 < kl - 0.15);

  // (1) Ratio-cancelling 3-RAY on (a, b, c)
  if (db0 > 0.25 && dc0 > 0.25 && dbc0 > 0.25 && b_ok && c_ok) {
    constexpr std::array<std::array<double, 3>, 8> triples = {{
        {0.45, 0.45, 0.45}, {0.8, 0.8, 0.8}, {1.3, 1.3, 1.3}, {2.1, 2.1, 2.1},
        {0.5, 1.0, 1.8}, {0.6, 0.5, 1.5}, {0.8, 0.5, 0.5}, {1.5, 0.7, 0.7}}};
    for (auto [sa, sb, sc] : triples) {
      double wa = up_add(u1, sa), wb = up_add(u1, up_add(vb1, sb)), wc = up_add(u1, up_add(vc1, sc));
      double c12 = chord_lo_band(0.0, 0.0, vb0, vb1, db0, u0, u1, sa, sb, k_eff, k_hi);
      double c13 = chord_lo_band(0.0, 0.0, vc0, vc1, dc0, u0, u1, sa, sc, k_eff, k_hi);
      double c23 = chord_lo_band(vb0, vb1, vc0, vc1, dbc0, u0, u1, sb, sc, k_eff, k_hi);
      if (c12 > 0.05 && c13 > 0.05 && c23 > 0.05) {
        double r1b = ray_dist_rho_hi(wa, 0.0, vb1, db0, k_eff);
        double r1c = ray_dist_rho_hi(wa, 0.0, vc1, dc0, k_eff);
        double r2a = ray_dist_rho_hi(wb, vb1, 0.0, db0, k_eff);
        double r2c = ray_dist_rho_hi(wb, vb1, vc1, dbc0, k_eff);
        double r3a = ray_dist_rho_hi(wc, vc1, 0.0, dc0, k_eff);
        double r3b = ray_dist_rho_hi(wc, vc1, vb1, dbc0, k_eff);
        double z1b_12 = zx_y_ov_zx_zy_hi(sa, sb, vb0, vb1, db0, c12, u0, u1, k_eff, k_hi, up_div_pos(r1b, c12));
        double z1c_13 = zx_y_ov_zx_zy_hi(sa, sc, vc0, vc1, dc0, c13, u0, u1, k_eff, k_hi, up_div_pos(r1c, c13));
        double z2a_12 = zx_y_ov_zx_zy_hi(sb, sa, 0.0, 0.0, db0, c12, u0, u1, k_eff, k_hi, up_div_pos(r2a, c12));
        double z2c_23 = zx_y_ov_zx_zy_hi(sb, sc, vc0, vc1, dbc0, c23, u0, u1, k_eff, k_hi, up_div_pos(r2c, c23));
        double z3a_13 = zx_y_ov_zx_zy_hi(sc, sa, 0.0, 0.0, dc0, c13, u0, u1, k_eff, k_hi, up_div_pos(r3a, c13));
        double z3b_23 = zx_y_ov_zx_zy_hi(sc, sb, vb0, vb1, dbc0, c23, u0, u1, k_eff, k_hi, up_div_pos(r3b, c23));
        double ab_z1 = pq_cancel_pyth_hi(ya, yb, vb0, vb1, db0, db1, dab_dd, u0, u1, sa, -1.0, false, k_eff, k_hi);
        double ba_z2 = pq_cancel_pyth_hi(ya, yb, vb0, vb1, db0, db1, dab_dd, u0, u1, sb, +1.0, true, k_eff, k_hi);
        double psi23 = std::min(
            up_add(up_mul_nn(ya, up_mul_nn(r2a, r3a)),
                   up_add(up_mul_nn(yb, up_mul_nn(up_div_pos(wb, db0), r3b)),
                          up_mul_nn(yc, up_mul_nn(r2c, up_div_pos(wc, dc0))))),
            up_add(ba_z2, up_mul_nn(wc, up_add(up_mul_nn(up_div_pos(wb, dbc0), dab_dd),
                                               up_mul_nn(r2c, dac_dd)))));
        double psi13 = std::min(
            up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, db0), r3a)),
                   up_add(up_mul_nn(yb, up_mul_nn(r1b, r3b)),
                          up_mul_nn(yc, up_mul_nn(r1c, up_div_pos(wc, dbc0))))),
            up_add(ab_z1, up_mul_nn(wc, up_add(up_mul_nn(up_div_pos(wa, dc0), dab_dd),
                                               up_mul_nn(r1c, dbc_dd)))));
        double psi12 = std::min(
            up_add(up_mul_nn(ya, up_mul_nn(up_div_pos(wa, dc0), r2a)),
                   up_add(up_mul_nn(yb, up_mul_nn(r1b, up_div_pos(wb, dbc0))),
                          up_mul_nn(yc, up_mul_nn(r1c, r2c)))),
            up_add(yc, up_add(up_mul_nn(wa, dac_dd),
                              up_mul_nn(wb, up_add(up_mul_nn(up_div_pos(wa, db0), dac_dd),
                                                   up_mul_nn(r1b, dbc_dd))))));
        double R1 = up_mul_nn(up_div_pos(wa, sa), up_mul_nn(z1b_12, z1c_13));
        double R2 = up_mul_nn(up_div_pos(wb, sb), up_mul_nn(z2a_12, z2c_23));
        double R3 = up_mul_nn(up_div_pos(wc, sc), up_mul_nn(z3a_13, z3b_23));
        if (up_add(up_mul_nn(psi23, R1), up_add(up_mul_nn(psi13, R2), up_mul_nn(psi12, R3))) <= target_lo) {
          return true;
        }
      }
    }
  }

  // (2) Ratio-cancelling 2-RAY + M1 + MSYM across all 3 pairings (p, q; r)
  struct PSpec {
    double vp0, vp1, vq0, vq1, vr0, vr1;
    double dpq0, dpq1, dpr0, dpr1, dqr0, dqr1;
    double yp, yq, yr, dpq_dd, dpr_dd, dqr_dd;
    bool is_a_first;
  };
  const PSpec spec_bc = (vc1 < vb0)
      ? PSpec{vc0, vc1, vb0, vb1, 0.0, 0.0, dbc0, dbc1, dc0, dc1, db0, db1, yc, yb, ya, dbc_dd, dac_dd, dab_dd, false}
      : PSpec{vb0, vb1, vc0, vc1, 0.0, 0.0, dbc0, dbc1, db0, db1, dc0, dc1, yb, yc, ya, dbc_dd, dab_dd, dac_dd, false};
  const std::array<PSpec, 3> specs = {{
      {0.0, 0.0, vb0, vb1, vc0, vc1, db0, db1, dc0, dc1, dbc0, dbc1, ya, yb, yc, dab_dd, dac_dd, dbc_dd, true},
      {0.0, 0.0, vc0, vc1, vb0, vb1, dc0, dc1, db0, db1, dbc0, dbc1, ya, yc, yb, dac_dd, dab_dd, dbc_dd, true},
      spec_bc}};

  for (const auto& S : specs) {
    // 2A) 2-RAY on (p, q)
    if (S.dpq0 > 0.20 && S.dpr0 > 0.25 && S.dqr0 > 0.25 && S.vp1 < kl - 0.15 && S.vq1 < kl - 0.15) {
      double dv_pq_lo = std::max({0.0, dn_sub(S.vp0, S.vq1), dn_sub(S.vq0, S.vp1)});
      double dv_pq_hi = std::max(up_sub(S.vp1, S.vq0), up_sub(S.vq1, S.vp0));
      double eb_pq0 = std::max(0.0, dn_sub(S.dpq0, dv_pq_hi));
      double pq_diff_sq = dn_mul_nn(eb_pq0, dn_add(dn_mul_nn(2.0, dv_pq_lo), eb_pq0));
      double dpq1_sq = up_mul_nn(S.dpq1, S.dpq1);
      constexpr std::array<std::pair<double, double>, 8> spq_list = {{
          {0.35, 0.35}, {0.6, 0.6}, {1.0, 1.0}, {1.6, 1.6},
          {0.5, 1.2}, {1.2, 0.5}, {0.6, 2.2}, {2.2, 0.6}}};
      for (auto [sp, sq] : spq_list) {
        double wp = up_add(u1, up_add(S.vp1, sp)), wq = up_add(u1, up_add(S.vq1, sq));
        double sc_pq = 1.0;
        if (k_hi > 0) {
          double kh = static_cast<double>(k_hi);
          sc_pq = dn_mul_nn(dn_div_pos(dn_add(1.0, dn_div_pos(dn_add(u0, sp), kh)), up_sub(1.0, dn_div_pos(S.vp0, kh))),
                            dn_div_pos(dn_add(1.0, dn_div_pos(dn_add(u0, sq), kh)), up_sub(1.0, dn_div_pos(S.vq0, kh))));
        }
        double ds_pq = dn_abs_diff(sp, sq);
        double z12 = std::max(dn_sub(S.dpq0, up_add(wp, wq)),
                              dn_sqrt(dn_add(dn_mul_nn(ds_pq, ds_pq),
                                             dn_mul_nn(sc_pq, pq_diff_sq))));
        if (z12 > 0.05) {
          double bp = up_div_pos(wp, dn_sub(kl, S.vp1)), bq = up_div_pos(wq, dn_sub(kl, S.vq1));
          double z1q = std::min(up_add(S.dpq1, wp),
              up_sqrt(up_add(up_mul_nn(up_add(1.0, bp), dpq1_sq),
                             up_mul_nn(up_mul_nn(kl, bp),
                                       std::max(0.0, up_sub(up_add(u1, up_add(sp, up_mul_nn(2.0, S.vq1))), S.vp0))))));
          double z2p = std::min(up_add(S.dpq1, wq),
              up_sqrt(up_add(up_mul_nn(up_add(1.0, bq), dpq1_sq),
                             up_mul_nn(up_mul_nn(kl, bq),
                                       std::max(0.0, up_sub(up_add(u1, up_add(sq, up_mul_nn(2.0, S.vp1))), S.vq0))))));
          double c12_r = dn_div_pos(z12, S.dpq0);
          double z1q_12 = zx_y_ov_zx_zy_hi(sp, sq, S.vq0, S.vq1, S.dpq0, c12_r, u0, u1, k_eff, k_hi, up_div_pos(z1q, z12));
          double z2p_12 = zx_y_ov_zx_zy_hi(sq, sp, S.vp0, S.vp1, S.dpq0, c12_r, u0, u1, k_eff, k_hi, up_div_pos(z2p, z12));
          double r1r = ray_dist_rho_hi(wp, S.vp1, S.vr1, S.dpr0, k_eff);
          double r2r = ray_dist_rho_hi(wq, S.vq1, S.vr1, S.dqr0, k_eff);
          double pq_z1 = S.is_a_first
              ? pq_cancel_pyth_hi(ya, S.yq, S.vq0, S.vq1, S.dpq0, S.dpq1, S.dpq_dd, u0, u1, sp, -1.0, false, k_eff, k_hi)
              : up_add(S.yq, up_mul_nn(wp, S.dpq_dd));
          double qp_z2 = S.is_a_first
              ? pq_cancel_pyth_hi(ya, S.yq, S.vq0, S.vq1, S.dpq0, S.dpq1, S.dpq_dd, u0, u1, sq, +1.0, true, k_eff, k_hi)
              : up_add(S.yp, up_mul_nn(wq, S.dpq_dd));
          double z2r_dpr = std::min(up_div_pos(up_add(S.dqr1, wq), S.dpr0),
                                    up_mul_nn(r2r, up_add(1.0, up_div_pos(S.dpq1, S.dpr0))));
          double z1r_dqr = std::min(up_div_pos(up_add(S.dpr1, wp), S.dqr0),
                                    up_mul_nn(r1r, up_add(1.0, up_div_pos(S.dpq1, S.dqr0))));
          double phi2_z1r = std::min({
              up_add(up_mul_nn(wq, up_mul_nn(z1r_dqr, S.dpq_dd)), up_mul_nn(up_mul_nn(r2r, r1r), up_add(S.yp, S.yr))),
              up_mul_nn(up_add(up_mul_nn(z2p, S.dpq_dd), up_mul_nn(r2r, up_add(S.yq, S.yr))), r1r),
              up_add(up_mul_nn(qp_z2, z1r_dqr),
                     up_add(up_mul_nn(up_div_pos(z2p, S.dqr0), up_mul_nn(r1r, S.yp)),
                            up_mul_nn(up_mul_nn(r2r, r1r), S.yr)))});
          double phi1_z2r = std::min({
              up_add(up_mul_nn(wp, up_mul_nn(z2r_dpr, S.dpq_dd)), up_mul_nn(up_mul_nn(r1r, r2r), up_add(S.yq, S.yr))),
              up_mul_nn(up_add(up_mul_nn(z1q, S.dpq_dd),
                               up_mul_nn(r1r, up_add(S.yp, S.yr))), r2r),
              up_add(up_mul_nn(pq_z1, z2r_dpr),
                     up_add(up_mul_nn(up_div_pos(z1q, S.dqr0), up_mul_nn(z2r_dpr, S.yq)),
                            up_mul_nn(up_mul_nn(r1r, r2r), S.yr)))});
          double psi_lag = up_add(up_mul_nn(S.yp, up_mul_nn(up_div_pos(wp, S.dpq0), up_div_pos(z2p, S.dpr0))),
                           up_add(up_mul_nn(S.yq, up_mul_nn(up_div_pos(z1q, S.dpq0), up_div_pos(wq, S.dqr0))),
                                  up_mul_nn(S.yr, up_mul_nn(r1r, r2r))));
          double psi_pq = up_add(pq_z1, up_add(up_mul_nn(z2r_dpr, up_mul_nn(wp, S.dpq_dd)),
                                               up_mul_nn(up_mul_nn(r1r, r2r), up_add(S.yq, S.yr))));
          double psi_r = up_add(S.yr, up_add(up_mul_nn(wp, S.dpr_dd),
                                up_mul_nn(wq, up_add(up_mul_nn(up_div_pos(wp, S.dpq0), S.dpr_dd),
                                                     up_mul_nn(up_div_pos(z1q, S.dpq0), S.dqr_dd)))));
          double env = up_add(std::min({psi_lag, psi_pq, psi_r}),
                       up_add(up_mul_nn(phi2_z1r, up_mul_nn(up_div_pos(wp, sp), z1q_12)),
                              up_mul_nn(phi1_z2r, up_mul_nn(up_div_pos(wq, sq), z2p_12))));
          if (env <= target_lo) return true;
        }
      }
    }

    // 2B) M1 & MSYM around m = (p + q)/2 (requires k_eff >= 5 for 4th/5th derivative Taylor remainder)
    if (k_eff >= 5 && S.dpr0 > 0.35 && S.dqr0 > 0.35 && S.dpq1 < 5.5) {
      double rp_lo = dn_sub(1.0, up_div_pos(std::min(S.vp1, kl), kl));
      double rq_lo = dn_sub(1.0, up_div_pos(std::min(S.vq1, kl), kl));
      double dpq1_sq = up_mul_nn(S.dpq1, S.dpq1);
      double rm_lo_sq = dn_sub(dn_mul_nn(0.5, dn_add(dn_mul_nn(rp_lo, rp_lo), dn_mul_nn(rq_lo, rq_lo))),
                               up_div_pos(dpq1_sq, dn_mul_nn(4.0, dn_mul_nn(kl, kl))));
      if (rm_lo_sq > 0.01) {
        double vm_hi = up_mul_nn(kl, up_sub(1.0, dn_sqrt(rm_lo_sq)));
        double vm_lo = dn_mul_nn(0.5, dn_add(S.vp0, S.vq0));
        if (k_hi > 0) {
          double kh = static_cast<double>(k_hi);
          double rp_hi = up_sub(1.0, dn_div_pos(std::min(S.vp0, kh), kh));
          double rq_hi = up_sub(1.0, dn_div_pos(std::min(S.vq0, kh), kh));
          double rm_hi_sq = up_sub(up_mul_nn(0.5, up_add(up_mul_nn(rp_hi, rp_hi), up_mul_nn(rq_hi, rq_hi))),
                                   dn_div_pos(dn_mul_nn(S.dpq0, S.dpq0), up_mul_nn(4.0, up_mul_nn(kh, kh))));
          vm_lo = std::max(vm_lo, dn_mul_nn(kh, dn_sub(1.0, up_sqrt(std::max(0.0, rm_hi_sq)))));
        }
        if (vm_hi < kl - 0.15) {
          double ym_pow = up_mul_nn(ya, dec_band_hi(vm_lo, k_eff, k_hi, 0));
          double ym2 = up_mul_nn(ya, dec_band_hi(vm_lo, k_eff, k_hi, 2));
          double vpq_min = std::min(S.vp0, S.vq0);
          double ypq4 = up_mul_nn(ya, dec_band_hi(vpq_min, k_eff, k_hi, 4));
          double ypq5 = up_mul_nn(ya, dec_band_hi(vpq_min, k_eff, k_hi, 5));
          double ypq_avg = up_mul_nn(0.5, up_add(S.yp, S.yq));
          double dpq1_4 = up_mul_nn(dpq1_sq, dpq1_sq);
          double dmr_sq_lo = dn_sub(dn_mul_nn(0.5, dn_add(dn_mul_nn(S.dpr0, S.dpr0),
                                                          dn_mul_nn(S.dqr0, S.dqr0))),
                                    up_mul_nn(0.25, dpq1_sq));
          // Note in M1 below, p is fixed with q as the second node; only subtract dv_pq_lo when S.vp1 <= S.vq0!
          double dv_p_le_q = (S.vp1 <= S.vq0) ? dn_sub(S.vq0, S.vp1) : 0.0;
          double dv_pq_abs_lo = std::max({0.0, dn_sub(S.vp0, S.vq1), dn_sub(S.vq0, S.vp1)});
          double dmr_ov_dpr = up_add(1.0, up_div_pos(up_mul_nn(0.5, S.dpq1), S.dpr0));
          double dmr_ov_dqr = up_add(1.0, up_div_pos(up_mul_nn(0.5, S.dpq1), S.dqr0));
          if (S.vr1 < kl - 0.15 && dmr_sq_lo > 0.01) {
            double dmr_lo = dn_sqrt(dmr_sq_lo);
            double sm_opt = std::max(0.10, (1.0 - 0.5 * (vm_lo + vm_hi) / kl) - 0.5 * (u0 + u1) - 0.5 * (vm_lo + vm_hi));
            for (double sm : {sm_opt, 0.3, 0.6, 1.0, 1.6}) {
              double wm_hi = up_add(u1, up_add(vm_hi, sm)), wm_lo = dn_add(u0, dn_add(vm_lo, sm));
              double rat_hi = up_div_pos(up_mul_nn(kl, wm_hi), dn_sub(kl, vm_hi));
              double rat_lo = (k_hi > 0)
                  ? dn_div_pos(dn_mul_nn(static_cast<double>(k_hi), wm_lo), up_sub(static_cast<double>(k_hi), vm_lo))
                  : wm_lo;
              double c_lin = std::max({up_sub(1.0, rat_lo), up_sub(rat_hi, 1.0), 0.0});
              double l1_lo = dn_mul_nn(dn_div_pos(static_cast<double>(k_eff - 2), dn_mul_nn(3.0, kl)), rat_lo);
              double l1_hi = (k_hi > 0)
                  ? up_mul_nn(up_div_pos(static_cast<double>(k_hi - 2), dn_mul_nn(3.0, static_cast<double>(k_hi))), rat_hi)
                  : up_div_pos(rat_hi, 3.0);
              double l1_f = std::max({up_sub(1.0, l1_lo), up_sub(l1_hi, 1.0), 0.0});
              double zeta_zm_hi = up_add(wm_hi, up_div_pos(S.dpq1, 12.0));
              double Cm = std::min(
                  up_add(up_mul_nn(wm_hi, S.dpq_dd), ypq_avg),
                  up_add(up_mul_nn(c_lin, ym_pow),
                         up_add(up_mul_nn(0.125, up_mul_nn(dpq1_sq, up_mul_nn(l1_f, ym2))),
                                up_add(up_mul_nn(up_div_pos(dpq1_4, 384.0), ypq4),
                                       up_mul_nn(up_div_pos(up_mul_nn(zeta_zm_hi, dpq1_4), 1920.0), ypq5)))));
              double zmp = (S.vp1 <= S.vq0)
                  ? midpoint_ray_p_hi(wm_lo, wm_hi, S.dpq1, dv_p_le_q)
                  : up_add(wm_hi, up_mul_nn(0.5, S.dpq1));
              double zmp_zmq = midpoint_ray_prod_hi(wm_lo, wm_hi, S.dpq1, dv_pq_abs_lo);
              double r_mr_dpr = up_add(dmr_ov_dpr, up_div_pos(wm_hi, S.dpr0));
              for (double sr : {0.45, 0.95, 1.7, 2.8}) {
                double wr = up_add(u1, up_add(S.vr1, sr));
                double c_mr = chord_lo_band(vm_lo, vm_hi, S.vr0, S.vr1, dmr_lo, u0, u1, sm, sr, k_eff, k_hi);
                if (c_mr > 0.05) {
                  double r_rp = ray_dist_rho_hi(wr, S.vr1, S.vp1, S.dpr0, k_eff);
                  double r_rq = ray_dist_rho_hi(wr, S.vr1, S.vq1, S.dqr0, k_eff);
                  double r_mr_dm = ray_dist_rho_hi(wm_hi, vm_hi, S.vr1, dmr_lo, k_eff);
                  double zm_zmr = zx_y_ov_zx_zy_hi(sm, sr, S.vr0, S.vr1, dmr_lo, c_mr, u0, u1, k_eff, k_hi, up_div_pos(r_mr_dm, c_mr));
                  double zr_m_zmr = zx_y_ov_zx_zy_hi(sr, sm, vm_lo, vm_hi, dmr_lo, c_mr, u0, u1, k_eff, k_hi,
                                                     up_div_pos(up_add(1.0, up_div_pos(wr, dmr_lo)), c_mr));
                  double r_rp_cmr = std::min(up_div_pos(r_rp, c_mr),
                      up_mul_nn(dmr_ov_dpr, up_add(zr_m_zmr, up_div_pos(up_mul_nn(0.5, S.dpq1), dn_mul_nn(c_mr, dmr_lo)))));
                  double mid_err = up_div_pos(up_add(up_mul_nn(wm_hi, ypq_avg),
                                                     up_mul_nn(0.25, up_mul_nn(dpq1_sq, S.dpq_dd))), dmr_lo);
                  double p_m_Rr = up_mul_nn(
                      up_add(up_mul_nn(up_add(Cm, mid_err), r_rp_cmr), up_mul_nn(zm_zmr, up_mul_nn(r_rp, S.yr))),
                      up_mul_nn(r_rq, up_div_pos(wr, sr)));
                  double phi_r = up_add(up_mul_nn(r_rp, S.dpq_dd),
                                        up_mul_nn(up_div_pos(wr, dn_mul_nn(S.dpr0, S.dqr0)), up_add(S.yq, S.yr)));
                  double p_r_Rm = up_mul_nn(phi_r, up_mul_nn(up_div_pos(zmp_zmq, sm), zm_zmr));
                  double psi = up_add(Cm, up_add(
                      up_mul_nn(up_div_pos(wr, S.dpr0), up_mul_nn(zmp, S.dpq_dd)),
                      up_mul_nn(r_mr_dpr, up_mul_nn(up_div_pos(wr, S.dqr0), up_add(S.yq, S.yr)))));
                  if (up_add(psi, up_add(p_m_Rr, p_r_Rm)) <= target_lo) return true;
                }
              }
            }
          }
          // MSYM around m = (p + q)/2
          for (double sm : {0.4, 0.8, 1.4}) {
            for (double tau : {0.5, 0.95, 1.6}) {
              double wm_hi = up_add(u1, up_add(vm_hi, sm)), wm_lo = dn_add(u0, dn_add(vm_lo, sm));
              double wjm_hi = up_hypot(wm_hi, tau);
              double wjm_sq = up_add(up_mul_nn(wm_hi, wm_hi), up_mul_nn(tau, tau));
              double kl_m_vh = dn_sub(kl, vm_hi), kl_m_vl = dn_sub(kl, vm_lo);
              double r_hi = up_div_pos(up_mul_nn(kl, wm_hi), kl_m_vh);
              double r_lo = dn_div_pos(dn_mul_nn(kl, wm_lo), up_sub(kl, vm_lo));
              double t_hi_s = up_div_pos(up_mul_nn(kl, tau), kl_m_vh);
              double t_lo_s = up_div_pos(up_mul_nn(kl, tau), kl_m_vl);
              double c_lin = std::max({
                  up_hypot(std::max(up_sub(wm_hi, 1.0), up_sub(1.0, wm_lo)), tau),
                  up_hypot(std::max(up_sub(r_hi, 1.0), up_sub(1.0, r_lo)), std::max(t_hi_s, t_lo_s))});
              double k23 = dn_div_pos(static_cast<double>(k_eff - 2), dn_mul_nn(3.0, kl));
              double l1_ms = std::max({
                  up_hypot(std::max(up_sub(up_div_pos(wm_hi, 3.0), 1.0), up_sub(1.0, dn_div_pos(wm_lo, 3.0))),
                           up_div_pos(tau, 3.0)),
                  up_hypot(std::max(up_sub(up_div_pos(r_hi, 3.0), 1.0), up_sub(1.0, dn_mul_nn(k23, r_lo))),
                           up_div_pos(std::max(t_hi_s, t_lo_s), 3.0))});
              double zeta_zj_hi = up_add(wjm_hi, up_div_pos(S.dpq1, 12.0));
              double Cj = std::min(
                  up_add(up_mul_nn(wjm_hi, S.dpq_dd), ypq_avg),
                  up_add(up_mul_nn(c_lin, ym_pow),
                         up_add(up_mul_nn(0.125, up_mul_nn(dpq1_sq, up_mul_nn(l1_ms, ym2))),
                                up_add(up_mul_nn(up_div_pos(dpq1_4, 384.0), ypq4),
                                       up_mul_nn(up_div_pos(up_mul_nn(zeta_zj_hi, dpq1_4), 1920.0), ypq5)))));
              double zjr_dpr = up_add(dmr_ov_dpr, up_div_pos(wjm_hi, S.dpr0));
              double zjr_dqr = up_add(dmr_ov_dqr, up_div_pos(wjm_hi, S.dqr0));
              double mid_err = up_div_pos(up_add(up_mul_nn(wjm_hi, ypq_avg),
                                                 up_mul_nn(0.25, up_mul_nn(dpq1_sq, S.dpq_dd))), S.dpr0);
              double phi_zjr = up_mul_nn(
                  up_add(up_mul_nn(dmr_ov_dpr, Cj), up_add(mid_err, up_mul_nn(zjr_dpr, S.yr))),
                  zjr_dqr);
              double h_sq = up_add(wjm_sq, up_mul_nn(0.25, dpq1_sq));
              double two_phi_Rj = up_mul_nn(2.0, up_mul_nn(phi_zjr,
                                  up_div_pos(h_sq, dn_mul_nn(2.0, dn_mul_nn(sm, tau)))));
              double psi_s = up_add(
                  up_mul_nn(up_mul_nn(zjr_dpr, zjr_dqr), S.yr),
                  up_add(up_mul_nn(up_div_pos(up_add(up_mul_nn(wjm_sq, dmr_ov_dpr),
                                   up_mul_nn(up_mul_nn(0.25, dpq1_sq), up_add(up_div_pos(wjm_hi, S.dpr0), zjr_dpr))),
                                   S.dqr0), S.dpq_dd),
                         up_mul_nn(up_div_pos(up_add(up_mul_nn(2.0, up_mul_nn(dmr_ov_dpr, wm_hi)),
                                                     up_div_pos(h_sq, S.dpr0)), S.dqr0), ypq_avg)));
              if (up_add(psi_s, two_phi_Rj) <= target_lo) return true;
            }
          }
        }
      }
    }
  }
  return false;
}

struct EBandBounds {
  double dt_hi = 0.0;
  double t_hi = 0.0;
  int k_ref = 3;

  static EBandBounds make(int k_lo, int k_hi) noexcept {
    EBandBounds b;
    if (k_hi > 0 && k_lo == k_hi) {
      b.k_ref = k_lo;
      b.dt_hi = 0.0;
      b.t_hi = up_div_pos(1.0, static_cast<double>(k_lo));
    } else if (k_hi > 0) {
      b.k_ref = (k_lo + k_hi) / 2;
      b.t_hi = up_div_pos(1.0, static_cast<double>(k_lo));
      double t_ref_lo = dn_div_pos(1.0, static_cast<double>(b.k_ref));
      double t_ref_hi = up_div_pos(1.0, static_cast<double>(b.k_ref));
      double t_lo = dn_div_pos(1.0, static_cast<double>(k_hi));
      b.dt_hi = std::max(up_sub(b.t_hi, t_ref_lo), up_sub(t_ref_hi, t_lo));
    } else {
      b.k_ref = 2 * k_lo;
      b.t_hi = up_div_pos(1.0, static_cast<double>(k_lo));
      b.dt_hi = up_div_pos(0.5, static_cast<double>(k_lo));
    }
    return b;
  }

  // Rigorous upper bounds on sup_{t' between 1/k and 1/k_ref} |d/dt' E_{t'}^{(m)}(xi)|
  // for xi in convex subset C subset D_k with |xi| <= W_hi and radial damping v_xi >= v_min_lo >= 0.
  void m012(double W_hi, double v_min_lo, int k_lo, int k_hi,
            double& m0, double& m1, double& m2) const noexcept {
    if (dt_hi <= 0.0) {
      m0 = m1 = m2 = 0.0;
      return;
    }
    double tw_hi = up_mul_nn(t_hi, W_hi);
    double om = dn_sub(1.0, tw_hi);
    if (om <= 0.1) {
      m0 = m1 = m2 = 1e12;
      return;
    }
    double w2 = up_mul_nn(W_hi, W_hi);
    double g0 = up_div_pos(up_mul_nn(w2, up_add(1.0, tw_hi)), dn_mul_nn(2.0, om));
    double eta = up_mul_nn(0.5, up_mul_nn(dt_hi, w2));
    double one_m_eta = dn_sub(1.0, eta);
    double Es_hi = (one_m_eta > 0.1) ? up_div_pos(1.0, one_m_eta) : 1e12;
    double eta_g = up_mul_nn(dt_hi, g0);
    double one_m_etag = dn_sub(1.0, eta_g);
    if (one_m_etag > 0.1) {
      double dec0 = dec_band_hi(v_min_lo, k_lo, k_hi, 0);
      Es_hi = std::min(Es_hi, up_div_pos(dec0, one_m_etag));
    }
    if (Es_hi >= 1e11) {
      m0 = m1 = m2 = 1e12;
      return;
    }
    m0 = up_mul_nn(Es_hi, g0);
    m1 = up_mul_nn(up_div_pos(Es_hi, om), up_add(g0, up_div_pos(W_hi, om)));
    double om2 = dn_mul_nn(om, om);
    m2 = up_mul_nn(up_div_pos(Es_hi, om2),
                   up_add(1.0, up_add(g0, up_div_pos(up_mul_nn(2.0, W_hi), om))));
  }
};

// First-order 2-variable complex Taylor model on B = {|db| <= rb, |dc| <= rc}:
//   f(wb0 + db, wc0 + dc) = c0 + cb * db + cc * dc + rho(db, dc),  |rho| <= rem.
struct TM1 {
  CIv c0;
  CIv cb;
  CIv cc;
  double rem = 0.0;

  static TM1 cst(CIv v) noexcept { return TM1{v, CIv::pt(0.0), CIv::pt(0.0), 0.0}; }
  static TM1 cst_d(double r, double i = 0.0) noexcept { return cst(CIv::pt(r, i)); }
};

inline double tm1_lin_hi(const TM1& a, double rb, double rc) noexcept {
  return up_add(up_mul_nn(civ_abs_hi(a.cb), rb), up_mul_nn(civ_abs_hi(a.cc), rc));
}
inline double tm1_abs_hi(const TM1& a, double rb, double rc) noexcept {
  return up_add(civ_abs_hi(a.c0), up_add(tm1_lin_hi(a, rb, rc), a.rem));
}
inline TM1 tm1_add(const TM1& a, const TM1& b) noexcept {
  return TM1{a.c0 + b.c0, a.cb + b.cb, a.cc + b.cc, up_add(a.rem, b.rem)};
}
inline TM1 tm1_sub(const TM1& a, const TM1& b) noexcept {
  return TM1{a.c0 - b.c0, a.cb - b.cb, a.cc - b.cc, up_add(a.rem, b.rem)};
}
inline TM1 tm1_scale(const TM1& a, Iv s) noexcept {
  return TM1{a.c0 * s, a.cb * s, a.cc * s, up_mul_nn(a.rem, iv_abs(s).hi)};
}
inline TM1 tm1_mul_c(const TM1& a, CIv c) noexcept {
  double cm = civ_abs_hi(c);
  return TM1{a.c0 * c, a.cb * c, a.cc * c, up_mul_nn(a.rem, cm)};
}
inline TM1 tm1_mul(const TM1& a, const TM1& b, double rb, double rc) noexcept {
  double la = tm1_lin_hi(a, rb, rc);
  double lb = tm1_lin_hi(b, rb, rc);
  double a0_l = up_add(civ_abs_hi(a.c0), la);
  double sup_b = up_add(civ_abs_hi(b.c0), up_add(lb, b.rem));
  double r_new = up_add(up_mul_nn(la, lb),
                        up_add(up_mul_nn(a0_l, b.rem), up_mul_nn(a.rem, sup_b)));
  return TM1{a.c0 * b.c0, a.c0 * b.cb + a.cb * b.c0, a.c0 * b.cc + a.cc * b.c0, r_new};
}
inline TM1 tm1_inv(const TM1& d, double d_min_lo, double rb, double rc) noexcept {
  double d0_lo = civ_abs_lo(d.c0);
  if (!(d0_lo > 0.0) || !(d_min_lo > 0.0)) {
    return TM1::cst_d(0.0, std::numeric_limits<double>::infinity());
  }
  double d0_lo_sq = dn_mul_nn(d0_lo, d0_lo);
  CIv inv0 = CIv::pt(1.0) / d.c0;
  CIv inv0_sq = inv0 * inv0;
  double dmax = up_add(tm1_lin_hi(d, rb, rc), d.rem);
  double r_new = up_add(up_div_pos(d.rem, d0_lo_sq),
                        up_div_pos(up_mul_nn(dmax, dmax), dn_mul_nn(d0_lo_sq, d_min_lo)));
  return TM1{inv0, (CIv::pt(0.0) - d.cb) * inv0_sq, (CIv::pt(0.0) - d.cc) * inv0_sq, r_new};
}
inline TM1 tm1_pow_uint(TM1 base, int exp, double rb, double rc) noexcept {
  TM1 res = TM1::cst_d(1.0, 0.0);
  TM1 cur = base;
  int e = exp;
  while (e > 0) {
    if (e & 1) res = tm1_mul(res, cur, rb, rc);
    e >>= 1;
    if (e > 0) cur = tm1_mul(cur, cur, rb, rc);
  }
  return res;
}

// Direct O(r^2) TM1 of (1 - w / k_ref)^{k_ref} for w = w0 + delta (|delta| <= r), is_b selects db vs dc!
inline TM1 tm1_ek_single(double x0, double y0, double r, int k_ref, bool is_b) noexcept {
  double kf = static_cast<double>(k_ref);
  CIv u0(Iv(1.0) - Iv(x0) / Iv(kf), Iv(0.0) - Iv(y0) / Iv(kf));
  CIv p_km1 = civ_pow_uint(u0, k_ref - 1);
  CIv p_k = p_km1 * u0;
  CIv deriv = CIv::pt(0.0) - p_km1;
  double r_base_max = up_add(civ_abs_hi(u0), up_div_pos(r, kf));
  double p_km2_hi = up_pow_uint(r_base_max, k_ref - 2);
  double c2_fac = up_div_pos(static_cast<double>(k_ref - 1), dn_mul_nn(2.0, kf));
  double rem = up_mul_nn(c2_fac, up_mul_nn(up_mul_nn(r, r), p_km2_hi));
  return is_b ? TM1{p_k, deriv, CIv::pt(0.0), rem} : TM1{p_k, CIv::pt(0.0), deriv, rem};
}

// Exact outward-rounded lower bound on inf_{k in band, u <= u1} [ sqrt((k + x)^2 + y^2) - k - u ].
// Since d/dk [ sqrt((k + x)^2 + y^2) - k ] = (k + x)/sqrt((k + x)^2 + y^2) - 1 <= 0 for ALL (x, y) in R^2,
// the infimum over k in [k_lo, k_hi] is achieved at k = k_hi (or k -> inf, limit = x, when k_hi <= 0).
inline double min_gap_lo(double z_re, double z_im, double u1, int /*k_lo*/, int k_hi) noexcept {
  if (k_hi > 0) {
    double kh = static_cast<double>(k_hi);
    double kh_x_lo = dn_add(kh, z_re);
    double kh_x_hi = up_add(kh, z_re);
    double y_abs = std::abs(z_im);
    if (kh_x_lo >= 0.0) {
      double y2_lo = dn_mul_nn(y_abs, y_abs);
      double hyp_hi = up_hypot(kh_x_hi, y_abs);
      double denom_hi = up_add(hyp_hi, kh_x_hi);
      double frac_lo = (denom_hi > 0.0) ? dn_div_pos(y2_lo, denom_hi) : 0.0;
      return dn_add(dn_sub(z_re, u1), frac_lo);
    }
    if (kh_x_hi <= 0.0) {
      double abs_kh_x_lo = -kh_x_hi; // exact negation of upper bound => lower bound on -(kh + x) >= 0
      return dn_sub(dn_sub(dn_hypot(abs_kh_x_lo, y_abs), kh), u1);
    }
    return dn_sub(dn_sub(y_abs, kh), u1);
  }
  return dn_sub(z_re, u1);
}

struct ZetaPt {
  double re;
  double im;
};

inline ZetaPt make_ray_zeta(double k_ref, double u1, double s, double tau, double dir_re, double dir_im) noexcept {
  double a = (k_ref + u1 + s) / k_ref;
  double b = tau / k_ref;
  double prod_re = a * dir_re - b * dir_im;
  double prod_im = a * dir_im + b * dir_re;
  return ZetaPt{k_ref * (prod_re - 1.0), k_ref * prod_im};
}

struct CompactBoxPrecomp {
  double xb0, xb1, yb0, yb1, xc0, xc1, yc0, yc1;
  double wbx0, wby0, wcx0, wcy0;
  double rb, rc;
  double db0, db1, dc0, dc1, dbc0, dbc1;
  double vb0, vc0;
  int k_lo, k_hi;
  EBandBounds eb;
  double dk_m0 = 0.0, dk_m1 = 0.0, dk_m2 = 0.0;

  TM1 wb_tm, wc_tm;

  // (1) TM1 Centered Lagrange:
  bool has_lag = false;
  TM1 inv_Da, Eb_ov_Db, Ec_ov_Dc;

  // (2) TM1 2+1 Divided Difference across 3 pairings:
  struct Pair21TM {
    bool valid = false;
    TM1 wp, wq, wr, wm, B, inv_D, Er, Ep, Eq;
    std::array<TM1, 3> dd;
  };
  std::array<Pair21TM, 3> p21;

  // (3) TM1 Centroid Series (s0, s1, s2 as O(r^2) Taylor models!):
  bool has_cent = false;
  TM1 w_mu, s0, s1, s2;

  // Fast double midpoint screen data:
  bool has_fast_lag_screen = false;
  double iDa_r = 0.0, iDa_i = 0.0, eDb_r = 0.0, eDb_i = 0.0, eDc_r = 0.0, eDc_i = 0.0;
};

CompactBoxPrecomp precompute_compact_box(
    double xb0, double xb1, double yb0, double yb1,
    double xc0, double xc1, double yc0, double yc1,
    int k_lo_eff, int k_hi) noexcept {
  CompactBoxPrecomp P;
  P.xb0 = xb0; P.xb1 = xb1; P.yb0 = yb0; P.yb1 = yb1;
  P.xc0 = xc0; P.xc1 = xc1; P.yc0 = yc0; P.yc1 = yc1;
  P.k_lo = k_lo_eff; P.k_hi = k_hi;
  P.eb = EBandBounds::make(k_lo_eff, k_hi);

  P.wbx0 = 0.5 * (xb0 + xb1);
  P.wby0 = 0.5 * (yb0 + yb1);
  P.wcx0 = 0.5 * (xc0 + xc1);
  P.wcy0 = 0.5 * (yc0 + yc1);
  P.rb = up_hypot(std::max(up_sub(xb1, P.wbx0), up_sub(P.wbx0, xb0)),
                  std::max(up_sub(yb1, P.wby0), up_sub(P.wby0, yb0)));
  P.rc = up_hypot(std::max(up_sub(xc1, P.wcx0), up_sub(P.wcx0, xc0)),
                  std::max(up_sub(yc1, P.wcy0), up_sub(P.wcy0, yc0)));

  double yb_lo_abs = (yb0 <= 0.0 && 0.0 <= yb1) ? 0.0 : std::min(std::abs(yb0), std::abs(yb1));
  double yb_hi_abs = std::max(std::abs(yb0), std::abs(yb1));
  P.db0 = dn_hypot(xb0, yb_lo_abs);
  P.db1 = up_hypot(xb1, yb_hi_abs);
  P.dc0 = dn_hypot(xc0, yc0);
  P.dc1 = up_hypot(xc1, yc1);
  double dx_lo = (xb1 < xc0) ? dn_sub(xc0, xb1) : ((xc1 < xb0) ? dn_sub(xb0, xc1) : 0.0);
  double dy_lo = (yb1 < yc0) ? dn_sub(yc0, yb1) : ((yc1 < yb0) ? dn_sub(yb0, yc1) : 0.0);
  P.dbc0 = dn_hypot(dx_lo, dy_lo);
  P.dbc1 = up_hypot(std::max(up_sub(xb1, xc0), up_sub(xc1, xb0)),
                    std::max(up_sub(yb1, yc0), up_sub(yc1, yb0)));

  double two_kl = dn_mul_nn(2.0, static_cast<double>(k_lo_eff));
  P.vb0 = std::max(0.0, dn_sub(xb0, up_div_pos(up_mul_nn(P.db1, P.db1), two_kl)));
  P.vc0 = std::max(0.0, dn_sub(xc0, up_div_pos(up_mul_nn(P.dc1, P.dc1), two_kl)));

  if (P.eb.dt_hi > 0.0) {
    double W_hi = std::max(P.db1, P.dc1);
    P.eb.m012(W_hi, 0.0, k_lo_eff, k_hi, P.dk_m0, P.dk_m1, P.dk_m2);
  }

  P.wb_tm = TM1{CIv::pt(P.wbx0, P.wby0), CIv::pt(1.0, 0.0), CIv::pt(0.0, 0.0), 0.0};
  P.wc_tm = TM1{CIv::pt(P.wcx0, P.wcy0), CIv::pt(0.0, 0.0), CIv::pt(1.0, 0.0), 0.0};
  int k_ref = P.eb.k_ref;
  double kf = static_cast<double>(k_ref);
  TM1 Eb_tm = tm1_ek_single(P.wbx0, P.wby0, P.rb, k_ref, true);
  TM1 Ec_tm = tm1_ek_single(P.wcx0, P.wcy0, P.rc, k_ref, false);
  if (P.eb.dt_hi > 0.0) {
    double mb0, mb1, mb2, mc0, mc1, mc2;
    P.eb.m012(P.db1, P.vb0, k_lo_eff, k_hi, mb0, mb1, mb2);
    P.eb.m012(P.dc1, P.vc0, k_lo_eff, k_hi, mc0, mc1, mc2);
    Eb_tm.rem = up_add(Eb_tm.rem, up_mul_nn(P.eb.dt_hi, mb0));
    Ec_tm.rem = up_add(Ec_tm.rem, up_mul_nn(P.eb.dt_hi, mc0));
  }

  // (1) TM1 Centered Lagrange
  if (P.db0 > 0.22 && P.dc0 > 0.22 && P.dbc0 > 0.22) {
    TM1 Da = tm1_mul(P.wb_tm, P.wc_tm, P.rb, P.rc);
    TM1 Db = tm1_mul(tm1_sub(TM1::cst_d(0.0), P.wb_tm), tm1_sub(P.wc_tm, P.wb_tm), P.rb, P.rc);
    TM1 Dc = tm1_mul(tm1_sub(TM1::cst_d(0.0), P.wc_tm), tm1_sub(P.wb_tm, P.wc_tm), P.rb, P.rc);
    if (civ_abs_lo(Da.c0) > 0.04 && civ_abs_lo(Db.c0) > 0.04 && civ_abs_lo(Dc.c0) > 0.04) {
      P.inv_Da = tm1_inv(Da, dn_mul_nn(P.db0, P.dc0), P.rb, P.rc);
      P.Eb_ov_Db = tm1_mul(Eb_tm, tm1_inv(Db, dn_mul_nn(P.db0, P.dbc0), P.rb, P.rc), P.rb, P.rc);
      P.Ec_ov_Dc = tm1_mul(Ec_tm, tm1_inv(Dc, dn_mul_nn(P.dc0, P.dbc0), P.rb, P.rc), P.rb, P.rc);
      P.has_lag = true;
    }
  }
  const bool well_separated = P.has_lag && P.db0 > 1.45 && P.dc0 > 1.45 && P.dbc0 > 1.45;

  // (2) TM1 2+1 Divided Difference across 3 pairings (needed only when not all well-separated)
  constexpr int N_DD = 16;
  std::array<Iv, N_DD + 1> ck_dd;
  ck_dd[0] = Iv(1.0);
  for (int n = 1; n <= N_DD; ++n) {
    Iv prod(1.0);
    for (int i = 0; i < n; ++i) prod = prod * (Iv(static_cast<double>(k_ref - i)) / Iv(kf));
    ck_dd[n] = prod / fact_iv(n);
  }
  double fact17_lo = fact_iv(17).lo;

  struct P21In {
    TM1 wp, wq, wr, Ep, Eq, Er;
    double dpr0, dqr0, W_pq, v_pq0;
  };
  const TM1 zero_tm = TM1::cst_d(0.0);
  const TM1 one_tm = TM1::cst_d(1.0);
  const std::array<P21In, 3> p21_ins = {{
      {zero_tm, P.wb_tm, P.wc_tm, one_tm, Eb_tm, Ec_tm, P.dc0, P.dbc0, P.db1, 0.0},
      {P.wb_tm, P.wc_tm, zero_tm, Eb_tm, Ec_tm, one_tm, P.db0, P.dc0, std::max(P.db1, P.dc1), std::min(P.vb0, P.vc0)},
      {zero_tm, P.wc_tm, P.wb_tm, one_tm, Ec_tm, Eb_tm, P.db0, P.dbc0, P.dc1, 0.0}}};

  for (int idx = 0; idx < 3; ++idx) {
    const auto& in = p21_ins[idx];
    auto& out = P.p21[idx];
    TM1 delta = tm1_scale(tm1_sub(in.wq, in.wp), Iv(0.5));
    double del_hi = tm1_abs_hi(delta, P.rb, P.rc);
    if (well_separated || in.dpr0 <= 0.25 || in.dqr0 <= 0.25 || del_hi > 2.6) continue;
    TM1 D_tm = tm1_mul(tm1_sub(in.wr, in.wp), tm1_sub(in.wr, in.wq), P.rb, P.rc);
    if (civ_abs_lo(D_tm.c0) <= 0.05) continue;
    out.wp = in.wp; out.wq = in.wq; out.wr = in.wr;
    out.Ep = in.Ep; out.Eq = in.Eq; out.Er = in.Er;
    out.wm = tm1_scale(tm1_add(in.wp, in.wq), Iv(0.5));
    out.B = tm1_sub(in.wr, out.wm);
    out.inv_D = tm1_inv(D_tm, dn_mul_nn(in.dpr0, in.dqr0), P.rb, P.rc);

    TM1 rm = tm1_sub(one_tm, tm1_scale(out.wm, Iv(1.0) / Iv(kf)));
    double rm_sup = tm1_abs_hi(rm, P.rb, P.rc);
    if (rm_sup > 1.05) continue; // avoid blowup when wide box sticks far outside disk
    int n_max = std::min(k_ref, N_DD);
    TM1 rm_base = (k_ref > N_DD) ? tm1_pow_uint(rm, k_ref - N_DD, P.rb, P.rc) : one_tm;
    std::array<TM1, N_DD + 1> rm_sm;
    rm_sm[0] = one_tm;
    for (int m = 1; m <= N_DD; ++m) rm_sm[m] = tm1_mul(rm_sm[m - 1], rm, P.rb, P.rc);
    std::array<TM1, N_DD + 3> del_p;
    del_p[0] = one_tm;
    for (int m = 1; m <= N_DD + 2; ++m) del_p[m] = tm1_mul(del_p[m - 1], delta, P.rb, P.rc);

    double rm_tail_base = (k_ref > N_DD + 1) ? up_pow_uint(std::max(1.0, rm_sup), k_ref - (N_DD + 1)) : 1.0;
    for (int j = 0; j < 3; ++j) {
      TM1 s = zero_tm;
      for (int n = 0; n <= n_max; ++n) {
        if (((n + j) & 1) == 1) {
          TM1 rp_pow = (k_ref <= N_DD) ? rm_sm[k_ref - n] : tm1_mul(rm_base, rm_sm[N_DD - n], P.rb, P.rc);
          TM1 term = tm1_scale(tm1_mul(rp_pow, del_p[n + j - 1], P.rb, P.rc), ck_dd[n]);
          s = (n & 1) ? tm1_sub(s, term) : tm1_add(s, term);
        }
      }
      if (k_ref > N_DD && del_hi > 0.0) {
        double d_pow = up_pow_uint(del_hi, 16 + j);
        double den = dn_mul_nn(fact17_lo, dn_sub(1.0, up_div_pos(del_hi, 18.0)));
        s.rem = up_add(s.rem, up_mul_nn(rm_tail_base, up_div_pos(d_pow, den)));
      }
      out.dd[j] = s;
    }
    if (P.eb.dt_hi > 0.0) {
      double mpq0, mpq1, mpq2;
      P.eb.m012(in.W_pq, in.v_pq0, k_lo_eff, k_hi, mpq0, mpq1, mpq2);
      out.dd[0].rem = up_add(out.dd[0].rem, up_mul_nn(P.eb.dt_hi, mpq1));
      out.dd[1].rem = up_add(out.dd[1].rem, up_mul_nn(P.eb.dt_hi, mpq0));
      out.dd[2].rem = up_add(out.dd[2].rem,
                             up_mul_nn(P.eb.dt_hi, up_mul_nn(up_mul_nn(del_hi, del_hi), mpq1)));
    }
    out.valid = true;
  }

  // (3) TM1 Centroid Series (compute_c2_centroid in TM1 arithmetic — O(r^2) remainder + full |r_mu|^{k-n} decay!)
  P.w_mu = tm1_scale(tm1_add(P.wb_tm, P.wc_tm), Iv(1.0) / Iv(3.0));
  TM1 da = P.w_mu;
  TM1 db_c = tm1_sub(P.w_mu, P.wb_tm);
  TM1 dc_c = tm1_sub(P.w_mu, P.wc_tm);
  double Delta_hi = std::max({tm1_abs_hi(da, P.rb, P.rc),
                              tm1_abs_hi(db_c, P.rb, P.rc),
                              tm1_abs_hi(dc_c, P.rb, P.rc)});
  if (!well_separated && Delta_hi <= 4.6) {
    TM1 r_mu = tm1_sub(one_tm, tm1_scale(P.w_mu, Iv(1.0) / Iv(kf)));
    double rmu_sup = tm1_abs_hi(r_mu, P.rb, P.rc);
    if (rmu_sup <= 1.04) {
      TM1 e2 = tm1_add(tm1_mul(da, db_c, P.rb, P.rc),
                       tm1_add(tm1_mul(db_c, dc_c, P.rb, P.rc), tm1_mul(dc_c, da, P.rb, P.rc)));
      TM1 neg_e2 = tm1_sub(zero_tm, e2);
      TM1 e3 = tm1_mul(tm1_mul(da, db_c, P.rb, P.rc), dc_c, P.rb, P.rc);
      constexpr int N_HG = 18;
      std::array<TM1, N_HG + 3> M;
      for (auto& m : M) m = zero_tm;
      M[2] = one_tm;
      for (int n = 4; n <= N_HG + 2; ++n) {
        M[n] = tm1_add(tm1_mul(neg_e2, M[n - 2], P.rb, P.rc), tm1_mul(e3, M[n - 3], P.rb, P.rc));
      }
      std::array<Iv, N_HG + 1> ck;
      ck[0] = Iv(1.0);
      for (int n = 1; n <= N_HG; ++n) {
        Iv prod(1.0);
        for (int i = 0; i < n; ++i) prod = prod * (Iv(static_cast<double>(k_ref - i)) / Iv(kf));
        ck[n] = prod / fact_iv(n);
      }
      if (k_ref <= N_HG) {
        std::array<TM1, N_HG + 1> rp;
        rp[0] = one_tm;
        for (int m = 1; m <= k_ref; ++m) rp[m] = tm1_mul(rp[m - 1], r_mu, P.rb, P.rc);
        P.s0 = zero_tm;
        for (int n = 2; n <= k_ref; ++n) P.s0 = tm1_add(P.s0, tm1_scale(tm1_mul(rp[k_ref - n], M[n], P.rb, P.rc), ck[n]));
        P.s1 = zero_tm;
        for (int n = 1; n <= k_ref; ++n) P.s1 = tm1_add(P.s1, tm1_scale(tm1_mul(rp[k_ref - n], M[n + 1], P.rb, P.rc), ck[n]));
        P.s2 = rp[k_ref];
        for (int n = 2; n <= k_ref; ++n) P.s2 = tm1_add(P.s2, tm1_scale(tm1_mul(rp[k_ref - n], M[n + 2], P.rb, P.rc), ck[n]));
      } else {
        TM1 rm_base = tm1_pow_uint(r_mu, k_ref - N_HG, P.rb, P.rc);
        std::array<TM1, N_HG + 1> rp;
        rp[0] = one_tm;
        for (int m = 1; m <= N_HG; ++m) rp[m] = tm1_mul(rp[m - 1], r_mu, P.rb, P.rc);
        TM1 s0 = zero_tm, s1 = zero_tm, s2 = rp[N_HG];
        for (int n = 2; n <= N_HG; ++n) s0 = tm1_add(s0, tm1_scale(tm1_mul(rp[N_HG - n], M[n], P.rb, P.rc), ck[n]));
        for (int n = 1; n <= N_HG - 1; ++n) s1 = tm1_add(s1, tm1_scale(tm1_mul(rp[N_HG - n], M[n + 1], P.rb, P.rc), ck[n]));
        for (int n = 2; n <= N_HG - 2; ++n) s2 = tm1_add(s2, tm1_scale(tm1_mul(rp[N_HG - n], M[n + 2], P.rb, P.rc), ck[n]));
        P.s0 = tm1_mul(rm_base, s0, P.rb, P.rc);
        P.s1 = tm1_mul(rm_base, s1, P.rb, P.rc);
        P.s2 = tm1_mul(rm_base, s2, P.rb, P.rc);
        double rm_tail = up_pow_uint(std::max(1.0, rmu_sup), k_ref - 17);
        double d17 = up_pow_uint(Delta_hi, 17);
        P.s0.rem = up_add(P.s0.rem, up_mul_nn(rm_tail, up_div_pos(d17, dn_mul_nn(2.0 * fact17_lo, dn_sub(1.0, up_div_pos(Delta_hi, 18.0))))));
        P.s1.rem = up_add(P.s1.rem, up_mul_nn(rm_tail, up_div_pos(up_mul_nn(9.5, d17), dn_mul_nn(fact17_lo, dn_sub(1.0, up_div_pos(up_mul_nn(10.0, Delta_hi), 171.0))))));
        P.s2.rem = up_add(P.s2.rem, up_mul_nn(rm_tail, up_div_pos(up_mul_nn(171.0, d17), dn_mul_nn(fact17_lo, dn_sub(1.0, up_div_pos(up_mul_nn(5.0, Delta_hi), 81.0))))));
      }
      if (P.eb.dt_hi > 0.0) {
        double hdt = up_mul_nn(0.5, P.eb.dt_hi);
        double d2 = up_mul_nn(Delta_hi, Delta_hi);
        P.s0.rem = up_add(P.s0.rem, up_mul_nn(hdt, P.dk_m2));
        P.s1.rem = up_add(P.s1.rem, up_mul_nn(hdt, up_add(up_mul_nn(Delta_hi, P.dk_m2),
                                                          up_mul_nn(2.0, P.dk_m1))));
        P.s2.rem = up_add(P.s2.rem, up_mul_nn(hdt, up_add(up_mul_nn(d2, P.dk_m2),
                                                          up_add(up_mul_nn(up_mul_nn(4.0, Delta_hi), P.dk_m1),
                                                                 up_mul_nn(2.0, P.dk_m0)))));
      }
      P.has_cent = true;
    }
  }

  // Fast double midpoint screen data:
  {
    double bx = P.wbx0, by = P.wby0, cx = P.wcx0, cy = P.wcy0;
    double db_c2 = bx * bx + by * by, dc_c2 = cx * cx + cy * cy;
    double dx = cx - bx, dy = cy - by, dbc_c2 = dx * dx + dy * dy;
    if (!P.has_cent && db_c2 > 0.0064 && dc_c2 > 0.0064 && dbc_c2 > 0.0064) {
      auto cdiv = [](double ar, double ai, double br, double bi) noexcept -> std::pair<double, double> {
        double d = br * br + bi * bi;
        return {(ar * br + ai * bi) / d, (ai * br - ar * bi) / d};
      };
      auto cpow_d = [](double br, double bi, int e) noexcept -> std::pair<double, double> {
        double rr = 1.0, ri = 0.0;
        while (e > 0) {
          if (e & 1) { double nr = rr * br - ri * bi; ri = rr * bi + ri * br; rr = nr; }
          e >>= 1;
          if (e > 0) { double nr = br * br - bi * bi; bi = 2.0 * br * bi; br = nr; }
        }
        return {rr, ri};
      };
      auto [ebr, ebi] = cpow_d(1.0 - bx / kf, -by / kf, k_ref);
      auto [ecr, eci] = cpow_d(1.0 - cx / kf, -cy / kf, k_ref);
      double dar = bx * cx - by * cy, dai = bx * cy + by * cx;
      double dbr = -(bx * dx - by * dy), dbi = -(bx * dy + by * dx);
      double dcr = (cx * dx - cy * dy), dci = (cx * dy + cy * dx);
      std::tie(P.iDa_r, P.iDa_i) = cdiv(1.0, 0.0, dar, dai);
      std::tie(P.eDb_r, P.eDb_i) = cdiv(ebr, ebi, dbr, dbi);
      std::tie(P.eDc_r, P.eDc_i) = cdiv(ecr, eci, dcr, dci);
      P.has_fast_lag_screen = true;
    }
  }

  return P;
}

// Upper bound on |Psi_k(zp, zq) * (zj + wb) * (zj + wc)| / a^k using O(r^2) TM1 product cancellation!
// Note: All leaf Taylor models (Eb_tm, Ec_tm, P.p21[i].dd[0..2], P.s0..s2) already enclose the full k-band!
double compact_psi_zbc_hi(const CompactBoxPrecomp& P, ZetaPt zj_pt, ZetaPt zp_pt, ZetaPt zq_pt) noexcept {
  CIv zj = CIv::pt(zj_pt.re, zj_pt.im);
  CIv z1 = CIv::pt(zp_pt.re, zp_pt.im);
  CIv z2 = CIv::pt(zq_pt.re, zq_pt.im);
  TM1 zjb = tm1_add(TM1::cst(zj), P.wb_tm);
  TM1 zjc = tm1_add(TM1::cst(zj), P.wc_tm);
  TM1 zj_bc = tm1_mul(zjb, zjc, P.rb, P.rc);

  double best = 1e18;
  if (P.has_cent) {
    TM1 zca = tm1_add(TM1::cst(z1), P.w_mu);
    TM1 zcb = tm1_add(TM1::cst(z2), P.w_mu);
    TM1 psi_tm = tm1_add(tm1_sub(tm1_mul(tm1_mul(zca, zcb, P.rb, P.rc), P.s0, P.rb, P.rc),
                                 tm1_mul(tm1_add(zca, zcb), P.s1, P.rb, P.rc)),
                         P.s2);
    TM1 prod = tm1_mul(psi_tm, zj_bc, P.rb, P.rc);
    best = std::min(best, tm1_abs_hi(prod, P.rb, P.rc));
  }
  if (P.has_lag) {
    TM1 z1b = tm1_add(TM1::cst(z1), P.wb_tm), z2b = tm1_add(TM1::cst(z2), P.wb_tm);
    TM1 z1c = tm1_add(TM1::cst(z1), P.wc_tm), z2c = tm1_add(TM1::cst(z2), P.wc_tm);
    TM1 psi_tm = tm1_add(tm1_mul_c(P.inv_Da, z1 * z2),
                 tm1_add(tm1_mul(tm1_mul(z1b, z2b, P.rb, P.rc), P.Eb_ov_Db, P.rb, P.rc),
                         tm1_mul(tm1_mul(z1c, z2c, P.rb, P.rc), P.Ec_ov_Dc, P.rb, P.rc)));
    TM1 prod = tm1_mul(psi_tm, zj_bc, P.rb, P.rc);
    best = std::min(best, tm1_abs_hi(prod, P.rb, P.rc));
  }
  for (const auto& q : P.p21) {
    if (!q.valid) continue;
    TM1 A1 = tm1_add(TM1::cst(z1), q.wm), A2 = tm1_add(TM1::cst(z2), q.wm);
    TM1 dd_F2 = tm1_add(tm1_mul(tm1_mul(A1, A2, P.rb, P.rc), q.dd[0], P.rb, P.rc),
                tm1_add(tm1_mul(tm1_add(A1, A2), q.dd[1], P.rb, P.rc), q.dd[2]));
    TM1 Fp = tm1_mul(q.Ep, tm1_mul(tm1_add(TM1::cst(z1), q.wp), tm1_add(TM1::cst(z2), q.wp), P.rb, P.rc), P.rb, P.rc);
    TM1 Fq = tm1_mul(q.Eq, tm1_mul(tm1_add(TM1::cst(z1), q.wq), tm1_add(TM1::cst(z2), q.wq), P.rb, P.rc), P.rb, P.rc);
    TM1 avg_F2 = tm1_scale(tm1_add(Fp, Fq), Iv(0.5));
    TM1 Fr = tm1_mul(q.Er, tm1_mul(tm1_add(TM1::cst(z1), q.wr), tm1_add(TM1::cst(z2), q.wr), P.rb, P.rc), P.rb, P.rc);
    TM1 num = tm1_sub(Fr, tm1_add(tm1_mul(q.B, dd_F2, P.rb, P.rc), avg_F2));
    TM1 psi_tm = tm1_mul(num, q.inv_D, P.rb, P.rc);
    TM1 prod = tm1_mul(psi_tm, zj_bc, P.rb, P.rc);
    best = std::min(best, tm1_abs_hi(prod, P.rb, P.rc));
  }
  return best;
}

// Standalone |Psi_k(z1, z2)| / a^k upper bound for 2-point envelope:
double compact_psi_only_hi(const CompactBoxPrecomp& P, ZetaPt zp_pt, ZetaPt zq_pt) noexcept {
  CIv z1 = CIv::pt(zp_pt.re, zp_pt.im);
  CIv z2 = CIv::pt(zq_pt.re, zq_pt.im);
  double best = 1e18;
  if (P.has_cent) {
    TM1 zca = tm1_add(TM1::cst(z1), P.w_mu), zcb = tm1_add(TM1::cst(z2), P.w_mu);
    TM1 psi_tm = tm1_add(tm1_sub(tm1_mul(tm1_mul(zca, zcb, P.rb, P.rc), P.s0, P.rb, P.rc),
                                 tm1_mul(tm1_add(zca, zcb), P.s1, P.rb, P.rc)), P.s2);
    best = std::min(best, tm1_abs_hi(psi_tm, P.rb, P.rc));
  }
  if (P.has_lag) {
    TM1 z1b = tm1_add(TM1::cst(z1), P.wb_tm), z2b = tm1_add(TM1::cst(z2), P.wb_tm);
    TM1 z1c = tm1_add(TM1::cst(z1), P.wc_tm), z2c = tm1_add(TM1::cst(z2), P.wc_tm);
    TM1 psi_tm = tm1_add(tm1_mul_c(P.inv_Da, z1 * z2),
                 tm1_add(tm1_mul(tm1_mul(z1b, z2b, P.rb, P.rc), P.Eb_ov_Db, P.rb, P.rc),
                         tm1_mul(tm1_mul(z1c, z2c, P.rb, P.rc), P.Ec_ov_Dc, P.rb, P.rc)));
    best = std::min(best, tm1_abs_hi(psi_tm, P.rb, P.rc));
  }
  for (const auto& q : P.p21) {
    if (!q.valid) continue;
    TM1 A1 = tm1_add(TM1::cst(z1), q.wm), A2 = tm1_add(TM1::cst(z2), q.wm);
    TM1 dd_F2 = tm1_add(tm1_mul(tm1_mul(A1, A2, P.rb, P.rc), q.dd[0], P.rb, P.rc),
                tm1_add(tm1_mul(tm1_add(A1, A2), q.dd[1], P.rb, P.rc), q.dd[2]));
    TM1 Fp = tm1_mul(q.Ep, tm1_mul(tm1_add(TM1::cst(z1), q.wp), tm1_add(TM1::cst(z2), q.wp), P.rb, P.rc), P.rb, P.rc);
    TM1 Fq = tm1_mul(q.Eq, tm1_mul(tm1_add(TM1::cst(z1), q.wq), tm1_add(TM1::cst(z2), q.wq), P.rb, P.rc), P.rb, P.rc);
    TM1 avg_F2 = tm1_scale(tm1_add(Fp, Fq), Iv(0.5));
    TM1 Fr = tm1_mul(q.Er, tm1_mul(tm1_add(TM1::cst(z1), q.wr), tm1_add(TM1::cst(z2), q.wr), P.rb, P.rc), P.rb, P.rc);
    TM1 psi_tm = tm1_mul(tm1_sub(Fr, tm1_add(tm1_mul(q.B, dd_F2, P.rb, P.rc), avg_F2)), q.inv_D, P.rb, P.rc);
    best = std::min(best, tm1_abs_hi(psi_tm, P.rb, P.rc));
  }
  return best;
}

// Upper bound on |Phi_k(zw) * (zj + wb) * (zj + wc)| / (k * a^{k-1}) using O(r^2) TM1 product cancellation!
double compact_phi_zbc_hi(const CompactBoxPrecomp& P, ZetaPt zj_pt, ZetaPt zw_pt) noexcept {
  CIv zj = CIv::pt(zj_pt.re, zj_pt.im);
  CIv zw = CIv::pt(zw_pt.re, zw_pt.im);
  TM1 zjb = tm1_add(TM1::cst(zj), P.wb_tm);
  TM1 zjc = tm1_add(TM1::cst(zj), P.wc_tm);
  TM1 zj_bc = tm1_mul(zjb, zjc, P.rb, P.rc);

  double best = 1e18;
  if (P.has_cent) {
    TM1 zcw = tm1_add(TM1::cst(zw), P.w_mu);
    TM1 phi_tm = tm1_sub(P.s1, tm1_mul(zcw, P.s0, P.rb, P.rc));
    TM1 prod = tm1_mul(phi_tm, zj_bc, P.rb, P.rc);
    best = std::min(best, tm1_abs_hi(prod, P.rb, P.rc));
  }
  if (P.has_lag) {
    TM1 zwb = tm1_add(TM1::cst(zw), P.wb_tm), zwc = tm1_add(TM1::cst(zw), P.wc_tm);
    TM1 phi_tm = tm1_add(tm1_mul_c(P.inv_Da, zw),
                 tm1_add(tm1_mul(zwb, P.Eb_ov_Db, P.rb, P.rc),
                         tm1_mul(zwc, P.Ec_ov_Dc, P.rb, P.rc)));
    TM1 prod = tm1_mul(phi_tm, zj_bc, P.rb, P.rc);
    best = std::min(best, tm1_abs_hi(prod, P.rb, P.rc));
  }
  for (const auto& q : P.p21) {
    if (!q.valid) continue;
    TM1 Aw = tm1_add(TM1::cst(zw), q.wm);
    TM1 dd_G1 = tm1_add(tm1_mul(Aw, q.dd[0], P.rb, P.rc), q.dd[1]);
    TM1 Gp = tm1_mul(q.Ep, tm1_add(TM1::cst(zw), q.wp), P.rb, P.rc);
    TM1 Gq = tm1_mul(q.Eq, tm1_add(TM1::cst(zw), q.wq), P.rb, P.rc);
    TM1 avg_G1 = tm1_scale(tm1_add(Gp, Gq), Iv(0.5));
    TM1 Gr = tm1_mul(q.Er, tm1_add(TM1::cst(zw), q.wr), P.rb, P.rc);
    TM1 phi_tm = tm1_mul(tm1_sub(Gr, tm1_add(tm1_mul(q.B, dd_G1, P.rb, P.rc), avg_G1)), q.inv_D, P.rb, P.rc);
    TM1 prod = tm1_mul(phi_tm, zj_bc, P.rb, P.rc);
    best = std::min(best, tm1_abs_hi(prod, P.rb, P.rc));
  }
  return best;
}

inline void fast_psi_phi_est(const CompactBoxPrecomp& P, ZetaPt zp, ZetaPt zq,
                             bool need_phi, double& psi_est, double& phi_p_est, double& phi_q_est) noexcept {
  if (P.has_cent) {
    double s0r = 0.5 * (P.s0.c0.re.lo + P.s0.c0.re.hi), s0i = 0.5 * (P.s0.c0.im.lo + P.s0.c0.im.hi);
    double s1r = 0.5 * (P.s1.c0.re.lo + P.s1.c0.re.hi), s1i = 0.5 * (P.s1.c0.im.lo + P.s1.c0.im.hi);
    double s2r = 0.5 * (P.s2.c0.re.lo + P.s2.c0.re.hi), s2i = 0.5 * (P.s2.c0.im.lo + P.s2.c0.im.hi);
    double mur = 0.5 * (P.w_mu.c0.re.lo + P.w_mu.c0.re.hi), mui = 0.5 * (P.w_mu.c0.im.lo + P.w_mu.c0.im.hi);
    double ar = zp.re + mur, ai = zp.im + mui, br = zq.re + mur, bi = zq.im + mui;
    double pr = ar * br - ai * bi, pi = ar * bi + ai * br;
    double sr = ar + br, si = ai + bi;
    double vr = (pr * s0r - pi * s0i) - (sr * s1r - si * s1i) + s2r;
    double vi = (pr * s0i + pi * s0r) - (sr * s1i + si * s1r) + s2i;
    psi_est = std::sqrt(vr * vr + vi * vi);
    if (need_phi) {
      double p1r = s1r - (ar * s0r - ai * s0i), p1i = s1i - (ar * s0i + ai * s0r);
      double p2r = s1r - (br * s0r - bi * s0i), p2i = s1i - (br * s0i + bi * s0r);
      phi_p_est = std::sqrt(p1r * p1r + p1i * p1i);
      phi_q_est = std::sqrt(p2r * p2r + p2i * p2i);
    }
    return;
  }
  if (P.has_fast_lag_screen) {
    double nar = zp.re * zq.re - zp.im * zq.im, nai = zp.re * zq.im + zp.im * zq.re;
    double pbr = zp.re + P.wbx0, pbi = zp.im + P.wby0, qbr = zq.re + P.wbx0, qbi = zq.im + P.wby0;
    double nbr = pbr * qbr - pbi * qbi, nbi = pbr * qbi + pbi * qbr;
    double pcr = zp.re + P.wcx0, pci = zp.im + P.wcy0, qcr = zq.re + P.wcx0, qci = zq.im + P.wcy0;
    double ncr = pcr * qcr - pci * qci, nci = pcr * qci + pci * qcr;
    double sr = (nar * P.iDa_r - nai * P.iDa_i) + (nbr * P.eDb_r - nbi * P.eDb_i) + (ncr * P.eDc_r - nci * P.eDc_i);
    double si = (nar * P.iDa_i + nai * P.iDa_r) + (nbr * P.eDb_i + nbi * P.eDb_r) + (ncr * P.eDc_i + nci * P.eDc_r);
    psi_est = std::sqrt(sr * sr + si * si);
    if (need_phi) {
      double s1r = (zp.re * P.iDa_r - zp.im * P.iDa_i) + (pbr * P.eDb_r - pbi * P.eDb_i) + (pcr * P.eDc_r - pci * P.eDc_i);
      double s1i = (zp.re * P.iDa_i + zp.im * P.iDa_r) + (pbr * P.eDb_i + pbi * P.eDb_r) + (pcr * P.eDc_i + pci * P.eDc_r);
      phi_p_est = std::sqrt(s1r * s1r + s1i * s1i);
      double s2r = (zq.re * P.iDa_r - zq.im * P.iDa_i) + (qbr * P.eDb_r - qbi * P.eDb_i) + (qcr * P.eDc_r - qci * P.eDc_i);
      double s2i = (zq.re * P.iDa_i + zq.im * P.iDa_r) + (qbr * P.eDb_i + qbi * P.eDb_r) + (qcr * P.eDc_i + qci * P.eDc_r);
      phi_q_est = std::sqrt(s2r * s2r + s2i * s2i);
    }
    return;
  }
  for (const auto& q : P.p21) {
    if (!q.valid) continue;
    auto mid = [](CIv z) noexcept -> std::pair<double, double> {
      return {0.5 * (z.re.lo + z.re.hi), 0.5 * (z.im.lo + z.im.hi)};
    };
    auto cmul = [](double ar, double ai, double br, double bi) noexcept -> std::pair<double, double> {
      return {ar * br - ai * bi, ar * bi + ai * br};
    };
    auto [wmr, wmi] = mid(q.wm.c0);
    auto [wpr, wpi] = mid(q.wp.c0);
    auto [wqr, wqi] = mid(q.wq.c0);
    auto [wrr, wri] = mid(q.wr.c0);
    auto [d0r, d0i] = mid(q.dd[0].c0);
    auto [d1r, d1i] = mid(q.dd[1].c0);
    auto [d2r, d2i] = mid(q.dd[2].c0);
    auto [b0r, b0i] = mid(q.B.c0);
    auto [er0r, er0i] = mid(q.Er.c0);
    auto [ep0r, ep0i] = mid(q.Ep.c0);
    auto [eq0r, eq0i] = mid(q.Eq.c0);
    auto [iDr, iDi] = mid(q.inv_D.c0);
    double invDm = std::sqrt(iDr * iDr + iDi * iDi);

    double a1r = zp.re + wmr, a1i = zp.im + wmi, a2r = zq.re + wmr, a2i = zq.im + wmi;
    auto [a12r, a12i] = cmul(a1r, a1i, a2r, a2i);
    auto [t0r, t0i] = cmul(a12r, a12i, d0r, d0i);
    auto [t1r, t1i] = cmul(a1r + a2r, a1i + a2i, d1r, d1i);
    auto [bdr, bdi] = cmul(b0r, b0i, t0r + t1r + d2r, t0i + t1i + d2i);
    auto [ppr, ppi] = cmul(zp.re + wpr, zp.im + wpi, zq.re + wpr, zq.im + wpi);
    auto [qqr, qqi] = cmul(zp.re + wqr, zp.im + wqi, zq.re + wqr, zq.im + wqi);
    auto [epr, epi] = cmul(ep0r, ep0i, ppr, ppi);
    auto [eqr, eqi] = cmul(eq0r, eq0i, qqr, qqi);
    auto [nrr, nri] = cmul(zp.re + wrr, zp.im + wri, zq.re + wrr, zq.im + wri);
    auto [err, eri] = cmul(er0r, er0i, nrr, nri);
    double numr = err - (bdr + 0.5 * (epr + eqr)), numi = eri - (bdi + 0.5 * (epi + eqi));
    psi_est = std::sqrt(numr * numr + numi * numi) * invDm;
    if (need_phi) {
      auto phi_1 = [&](ZetaPt w) noexcept {
        double awr = w.re + wmr, awi = w.im + wmi;
        auto [g0r, g0i] = cmul(awr, awi, d0r, d0i);
        auto [bg_r, bg_i] = cmul(b0r, b0i, g0r + d1r, g0i + d1i);
        auto [gp_r, gp_i] = cmul(ep0r, ep0i, w.re + wpr, w.im + wpi);
        auto [gq_r, gq_i] = cmul(eq0r, eq0i, w.re + wqr, w.im + wqi);
        auto [gr_r, gr_i] = cmul(er0r, er0i, w.re + wrr, w.im + wri);
        double nr = gr_r - (bg_r + 0.5 * (gp_r + gq_r)), ni = gr_i - (bg_i + 0.5 * (gp_i + gq_i));
        return std::sqrt(nr * nr + ni * ni) * invDm;
      };
      phi_p_est = phi_1(zp);
      phi_q_est = phi_1(zq);
    }
    return;
  }
  psi_est = phi_p_est = phi_q_est = 1e9;
}

inline double fast_mz_est(const CompactBoxPrecomp& P, ZetaPt z) noexcept {
  return std::sqrt(z.re * z.re + z.im * z.im) *
         std::sqrt((z.re + P.wbx0) * (z.re + P.wbx0) + (z.im + P.wby0) * (z.im + P.wby0)) *
         std::sqrt((z.re + P.wcx0) * (z.re + P.wcx0) + (z.im + P.wcy0) * (z.im + P.wcy0));
}

inline double fast_est_3pt(const CompactBoxPrecomp& P, ZetaPt z0, ZetaPt z1, ZetaPt z2,
                           double u1, double ya_hi) noexcept {
  double g0 = min_gap_lo(z0.re, z0.im, u1, P.k_lo, P.k_hi);
  double g1 = min_gap_lo(z1.re, z1.im, u1, P.k_lo, P.k_hi);
  double g2 = min_gap_lo(z2.re, z2.im, u1, P.k_lo, P.k_hi);
  if (g0 <= 0.02 || g1 <= 0.02 || g2 <= 0.02) return 1e9;
  double d01 = std::sqrt((z0.re - z1.re) * (z0.re - z1.re) + (z0.im - z1.im) * (z0.im - z1.im));
  double d02 = std::sqrt((z0.re - z2.re) * (z0.re - z2.re) + (z0.im - z2.im) * (z0.im - z2.im));
  double d12 = std::sqrt((z1.re - z2.re) * (z1.re - z2.re) + (z1.im - z2.im) * (z1.im - z2.im));
  if (d01 <= 1e-4 || d02 <= 1e-4 || d12 <= 1e-4) return 1e9;
  double p12, p20, p01, d1, d2;
  fast_psi_phi_est(P, z1, z2, false, p12, d1, d2);
  fast_psi_phi_est(P, z2, z0, false, p20, d1, d2);
  fast_psi_phi_est(P, z0, z1, false, p01, d1, d2);
  return ya_hi * (p12 * fast_mz_est(P, z0) / (g0 * d01 * d02) +
                  p20 * fast_mz_est(P, z1) / (g1 * d01 * d12) +
                  p01 * fast_mz_est(P, z2) / (g2 * d02 * d12));
}

inline double fast_est_2pt(const CompactBoxPrecomp& P, ZetaPt z1, ZetaPt z2,
                           double u1, double ya_hi) noexcept {
  double g1 = min_gap_lo(z1.re, z1.im, u1, P.k_lo, P.k_hi);
  double g2 = min_gap_lo(z2.re, z2.im, u1, P.k_lo, P.k_hi);
  if (g1 <= 0.02 || g2 <= 0.02) return 1e9;
  double d12 = std::sqrt((z1.re - z2.re) * (z1.re - z2.re) + (z1.im - z2.im) * (z1.im - z2.im));
  if (d12 <= 1e-4) return 1e9;
  double psi, p1, p2;
  fast_psi_phi_est(P, z1, z2, true, psi, p1, p2);
  return ya_hi * (psi + (p2 * (fast_mz_est(P, z1) / g1) + p1 * (fast_mz_est(P, z2) / g2)) / d12);
}

bool try_compact_3pt(const CompactBoxPrecomp& P, ZetaPt z0, ZetaPt z1, ZetaPt z2,
                     double u1, double ya_hi, double target_lo) noexcept {
  double g0 = min_gap_lo(z0.re, z0.im, u1, P.k_lo, P.k_hi);
  double g1 = min_gap_lo(z1.re, z1.im, u1, P.k_lo, P.k_hi);
  double g2 = min_gap_lo(z2.re, z2.im, u1, P.k_lo, P.k_hi);
  if (g0 <= 0.02 || g1 <= 0.02 || g2 <= 0.02) return false;
  double d01 = dn_hypot(dn_abs_diff(z0.re, z1.re), dn_abs_diff(z0.im, z1.im));
  double d02 = dn_hypot(dn_abs_diff(z0.re, z2.re), dn_abs_diff(z0.im, z2.im));
  double d12 = dn_hypot(dn_abs_diff(z1.re, z2.re), dn_abs_diff(z1.im, z2.im));
  if (d01 <= 1e-4 || d02 <= 1e-4 || d12 <= 1e-4) return false;

  double t0 = up_div_pos(up_mul_nn(up_hypot(z0.re, z0.im), compact_psi_zbc_hi(P, z0, z1, z2)),
                         dn_mul_nn(g0, dn_mul_nn(d01, d02)));
  double t1 = up_div_pos(up_mul_nn(up_hypot(z1.re, z1.im), compact_psi_zbc_hi(P, z1, z2, z0)),
                         dn_mul_nn(g1, dn_mul_nn(d01, d12)));
  double t2 = up_div_pos(up_mul_nn(up_hypot(z2.re, z2.im), compact_psi_zbc_hi(P, z2, z0, z1)),
                         dn_mul_nn(g2, dn_mul_nn(d02, d12)));
  return up_mul_nn(ya_hi, up_add(t0, up_add(t1, t2))) <= target_lo;
}

bool try_compact_2pt(const CompactBoxPrecomp& P, ZetaPt z1, ZetaPt z2,
                     double u1, double ya_hi, double target_lo) noexcept {
  double g1 = min_gap_lo(z1.re, z1.im, u1, P.k_lo, P.k_hi);
  double g2 = min_gap_lo(z2.re, z2.im, u1, P.k_lo, P.k_hi);
  double d12 = dn_hypot(dn_abs_diff(z1.re, z2.re), dn_abs_diff(z1.im, z2.im));
  if (g1 <= 0.02 || g2 <= 0.02 || d12 <= 1e-4) return false;

  double psi = compact_psi_only_hi(P, z1, z2);
  double t1 = up_mul_nn(compact_phi_zbc_hi(P, z1, z2), up_div_pos(up_hypot(z1.re, z1.im), g1));
  double t2 = up_mul_nn(compact_phi_zbc_hi(P, z2, z1), up_div_pos(up_hypot(z2.re, z2.im), g2));
  return up_mul_nn(ya_hi, up_add(psi, up_div_pos(up_add(t1, t2), d12))) <= target_lo;
}

bool check_compact_u_band(const CompactBoxPrecomp& P, double u0, double u1, double target_lo) noexcept {
  double ya_hi = ya_band_hi(P.k_lo, u0);
  double k_ref = static_cast<double>(P.eb.k_ref);

  auto norm_dir = [](double rx, double ry) noexcept -> std::pair<double, double> {
    double n = std::sqrt(rx * rx + ry * ry);
    if (n <= 0.02) return {1.0, 0.0};
    return {rx / n, ry / n};
  };
  auto [eb_re, eb_im] = norm_dir(1.0 - P.wbx0 / k_ref, -P.wby0 / k_ref);
  auto [ec_re, ec_im] = norm_dir(1.0 - P.wcx0 / k_ref, -P.wcy0 / k_ref);
  double wmux = (P.wbx0 + P.wcx0) / 3.0, wmuy = (P.wby0 + P.wcy0) / 3.0;
  auto [emu_re, emu_im] = norm_dir(1.0 - wmux / k_ref, -wmuy / k_ref);

  struct Best3 { double est = 1e9; ZetaPt z0{}, z1{}, z2{}; };
  struct Best2 { double est = 1e9; ZetaPt z1{}, z2{}; };
  Best3 b3_1, b3_2;
  Best2 b2_1, b2_2;
  auto cand3 = [&](ZetaPt z0, ZetaPt z1, ZetaPt z2) noexcept {
    double e = fast_est_3pt(P, z0, z1, z2, u1, ya_hi);
    if (e < b3_1.est) { b3_2 = b3_1; b3_1 = {e, z0, z1, z2}; }
    else if (e < b3_2.est) { b3_2 = {e, z0, z1, z2}; }
  };
  auto cand2 = [&](ZetaPt z1, ZetaPt z2) noexcept {
    double e = fast_est_2pt(P, z1, z2, u1, ya_hi);
    if (e < b2_1.est) { b2_2 = b2_1; b2_1 = {e, z1, z2}; }
    else if (e < b2_2.est) { b2_2 = {e, z1, z2}; }
  };

  // Circular / rational-Pythagorean arc rotations (critical for small k = 3..12 where circle curvature matters!):
  constexpr std::array<std::pair<double, double>, 7> arc_rot = {{
      {0.98384369, 0.17902957}, {0.94923542, 0.31456656}, {0.86781918, 0.49688014},
      {0.69670671, 0.71735609}, {0.40848744, 0.91276394}, {0.02079483, 0.99978376},
      {-0.50000000, 0.86602540}}};

  if (P.k_hi > 0 && P.k_lo <= 36) {
    // Circular arc probes z_0 = r_s * ed, z_{1,2} = z_0 * e^{+- i theta} on true circle |z| = 1 + (rho/k)*s!
    const std::array<double, 4> s_circ = {
        0.55, 1.15, 2.10, std::max(0.85, 0.35 * (k_ref + u1))};
    const std::array<std::pair<double, double>, 2> cdirs = {{{1.0, 0.0}, {emu_re, emu_im}}};
    for (auto [dr, di] : cdirs) {
      for (double s : s_circ) {
        double rs = (k_ref + u1 + s) / k_ref;
        double z0r = rs * dr, z0i = rs * di;
        ZetaPt z0{k_ref * (z0r - 1.0), k_ref * z0i};
        for (auto [cr, ci] : arc_rot) {
          ZetaPt z1{k_ref * (z0r * cr - z0i * ci - 1.0), k_ref * (z0r * ci + z0i * cr)};
          ZetaPt z2{k_ref * (z0r * cr + z0i * ci - 1.0), k_ref * (-z0r * ci + z0i * cr)};
          cand3(z0, z1, z2);
          cand2(z1, z2);
        }
      }
    }
  }

  const std::array<double, 5> s_rays = {0.45, 0.85, 1.45, 2.25, std::max(0.8, 0.85 * u1)};
  for (double s : s_rays) {
    cand3(ZetaPt{u1 + s, 0.0}, ZetaPt{u1 + s, -P.wby0}, ZetaPt{u1 + s, -P.wcy0});
    ZetaPt za{u1 + s, 0.0};
    ZetaPt zb = make_ray_zeta(k_ref, u1, s, 0.0, eb_re, eb_im);
    ZetaPt zc = make_ray_zeta(k_ref, u1, s, 0.0, ec_re, ec_im);
    cand3(za, zb, zc);
    cand2(za, zb);
    cand2(za, zc);
    cand2(zb, zc);
  }
  for (auto [e1r, e1i, e2r, e2i] : std::array<std::array<double, 4>, 3>{{
      {1.0, 0.0, eb_re, eb_im}, {1.0, 0.0, ec_re, ec_im}, {eb_re, eb_im, ec_re, ec_im}}}) {
    for (auto [s1, s2] : std::array<std::pair<double, double>, 2>{{{0.55, 1.55}, {1.55, 0.55}}}) {
      cand2(make_ray_zeta(k_ref, u1, s1, 0.0, e1r, e1i),
            make_ray_zeta(k_ref, u1, s2, 0.0, e2r, e2i));
    }
  }

  const std::array<std::pair<double, double>, 2> dirs = {{{1.0, 0.0}, {emu_re, emu_im}}};
  const std::array<double, 6> taus = {0.35, 0.65, 1.25, 2.05, 3.15, std::max(0.9, 0.95 * u1)};
  for (auto [dr, di] : dirs) {
    for (double s : s_rays) {
      ZetaPt z0 = make_ray_zeta(k_ref, u1, s, 0.0, dr, di);
      for (double tau : taus) {
        ZetaPt z1 = make_ray_zeta(k_ref, u1, s, tau, dr, di);
        ZetaPt z2 = make_ray_zeta(k_ref, u1, s, -tau, dr, di);
        cand3(z0, z1, z2);
        cand2(z1, z2);
      }
    }
  }

  const std::array<std::array<double, 4>, 3> pair_mids = {{
      {0.5 * (P.wbx0 + P.wcx0), 0.5 * (P.wby0 + P.wcy0), 0.0, 0.0},
      {0.5 * P.wbx0, 0.5 * P.wby0, P.wcx0, P.wcy0},
      {0.5 * P.wcx0, 0.5 * P.wcy0, P.wbx0, P.wby0}}};
  for (auto [mx, my, sx_p, sy_p] : pair_mids) {
    auto [emr, emi] = norm_dir(1.0 - mx / k_ref, -my / k_ref);
    auto [esr, esi] = norm_dir(1.0 - sx_p / k_ref, -sy_p / k_ref);
    for (double sm : {0.38, 0.80, 1.45, std::max(0.8, 0.8 * u1)}) {
      ZetaPt zm = make_ray_zeta(k_ref, u1, sm, 0.0, emr, emi);
      for (double sr : {0.48, 1.05, 1.90}) {
        cand2(zm, make_ray_zeta(k_ref, u1, sr, 0.0, esr, esi));
      }
      ZetaPt zr_eq = make_ray_zeta(k_ref, u1, sm, 0.0, esr, esi);
      for (double tau : {0.35, 0.60, 1.20, 2.10, 3.10}) {
        ZetaPt z1 = make_ray_zeta(k_ref, u1, sm, tau, emr, emi);
        ZetaPt z2 = make_ray_zeta(k_ref, u1, sm, -tau, emr, emi);
        cand2(z1, z2);
        cand3(zr_eq, z1, z2);
      }
      if (P.k_hi > 0 && P.k_lo <= 20) {
        double rs = (k_ref + u1 + sm) / k_ref;
        double zmr = rs * emr, zmi = rs * emi;
        for (int ai = 0; ai < 5; ++ai) {
          auto [cr, ci] = arc_rot[ai];
          ZetaPt z1{k_ref * (zmr * cr - zmi * ci - 1.0), k_ref * (zmr * ci + zmi * cr)};
          ZetaPt z2{k_ref * (zmr * cr + zmi * ci - 1.0), k_ref * (-zmr * ci + zmi * cr)};
          cand2(z1, z2);
          cand3(zr_eq, z1, z2);
        }
      }
    }
  }

  double cutoff = target_lo + 0.08;
  if (b2_1.est <= b3_1.est) {
    if (b2_1.est <= cutoff && try_compact_2pt(P, b2_1.z1, b2_1.z2, u1, ya_hi, target_lo)) return true;
    if (b3_1.est <= cutoff && try_compact_3pt(P, b3_1.z0, b3_1.z1, b3_1.z2, u1, ya_hi, target_lo)) return true;
    if (b2_2.est <= cutoff && try_compact_2pt(P, b2_2.z1, b2_2.z2, u1, ya_hi, target_lo)) return true;
    if (b3_2.est <= cutoff && try_compact_3pt(P, b3_2.z0, b3_2.z1, b3_2.z2, u1, ya_hi, target_lo)) return true;
  } else {
    if (b3_1.est <= cutoff && try_compact_3pt(P, b3_1.z0, b3_1.z1, b3_1.z2, u1, ya_hi, target_lo)) return true;
    if (b2_1.est <= cutoff && try_compact_2pt(P, b2_1.z1, b2_1.z2, u1, ya_hi, target_lo)) return true;
    if (b3_2.est <= cutoff && try_compact_3pt(P, b3_2.z0, b3_2.z1, b3_2.z2, u1, ya_hi, target_lo)) return true;
    if (b2_2.est <= cutoff && try_compact_2pt(P, b2_2.z1, b2_2.z2, u1, ya_hi, target_lo)) return true;
  }
  return false;
}

// ---------------------------------------------------------------------------
// Drivers for exterior and compact parts
// ---------------------------------------------------------------------------

struct UBand {
  double u0;
  double u1;
};

std::vector<UBand> make_u_list(const GridData& g) {
  std::vector<UBand> out;
  out.reserve(g.u_bands.size());
  double den = static_cast<double>(g.u_denom);
  for (auto [a, b] : g.u_bands) {
    out.push_back(UBand{dn_div_pos(static_cast<double>(a), den),
                        up_div_pos(static_cast<double>(b), den)});
  }
  return out;
}

uint64_t verify_exterior(const GridData& g, double target_lo) {
  const double D0 = dn_div_pos(static_cast<double>(g.d0_num), static_cast<double>(g.d0_den));
  const double S0 = up_div_pos(static_cast<double>(g.s0_num), static_cast<double>(g.s0_den));
  const double V0 = dn_div_pos(static_cast<double>(g.vc_num), static_cast<double>(g.vc_den));
  const double V_cap = dn_div_pos(static_cast<double>(g.vcap_num), static_cast<double>(g.vcap_den));
  const auto u_list = make_u_list(g);

  uint64_t total_nodes = 0;
  double max_deep = 0.0;

  for (auto [kl, kh] : g.exterior_k_bands) {
    // 1A) DeepInterior across all u_bands
    for (const auto& ub : u_list) {
      double bnd = deep_interior_cell_hi(ub.u0, ub.u1, kl, kh, V0, D0, S0);
      max_deep = std::max(max_deep, bnd);
      if (!(bnd <= target_lo)) {
        fail("DeepInterior exceeded target at k_lo=" + std::to_string(kl) +
             ", u0=" + std::to_string(ub.u0) + " (bound=" + std::to_string(bnd) + ")");
      }
      ++total_nodes;
    }

    // 1B) T3: 2D spatial tree on [0, V_cap]^2 with adaptive u-band refinement
    {
      auto rec_t3 = [&](auto& self, std::array<std::pair<double, double>, 2> box,
                        const std::vector<UBand>& act, int depth) -> void {
        ++total_nodes;
        if (box[0].first >= V0 && box[1].first >= V0) return;
        double rel_sp = std::max((box[0].second - box[0].first) / V_cap,
                                 (box[1].second - box[1].first) / V_cap);
        std::vector<UBand> rem;
        for (const auto& ub : act) {
          if (check_T3_box(ub.u0, ub.u1, box[0].first, box[0].second, box[1].first, box[1].second,
                           kl, kh, V0, V_cap, D0, S0, target_lo)) {
            continue;
          }
          if ((ub.u1 - ub.u0) > 0.5 * (1.0 + ub.u0) * rel_sp && (ub.u1 - ub.u0) > 1e-5) {
            double um = 0.5 * (ub.u0 + ub.u1);
            if (!check_T3_box(ub.u0, um, box[0].first, box[0].second, box[1].first, box[1].second,
                              kl, kh, V0, V_cap, D0, S0, target_lo)) rem.push_back({ub.u0, um});
            if (!check_T3_box(um, ub.u1, box[0].first, box[0].second, box[1].first, box[1].second,
                              kl, kh, V0, V_cap, D0, S0, target_lo)) rem.push_back({um, ub.u1});
          } else {
            rem.push_back(ub);
          }
        }
        if (rem.empty()) return;
        if (depth >= 26) {
          fail("T3 max depth at k_lo=" + std::to_string(kl) + " wb=(" + std::to_string(box[0].first) + "," + std::to_string(box[0].second) + ") wc=(" + std::to_string(box[1].first) + "," + std::to_string(box[1].second) + ") u=(" + std::to_string(rem[0].u0) + "," + std::to_string(rem[0].u1) + ")");
        }
        int best_i = (box[0].second - box[0].first >= box[1].second - box[1].first) ? 0 : 1;
        double mid = 0.5 * (box[best_i].first + box[best_i].second);
        auto bL = box, bR = box;
        bL[best_i].second = mid;
        bR[best_i].first = mid;
        self(self, bL, rem, depth + 1);
        self(self, bR, rem, depth + 1);
      };
      rec_t3(rec_t3, {{{0.0, V_cap}, {0.0, V_cap}}}, u_list, 0);
    }

    // 1C) T1: 3D spatial tree on (vb, eb, wc) in [0, S0] x [0, S0] x [0, V_cap] with adaptive u refinement
    {
      const std::array<double, 3> sc = {S0, S0, V_cap};
      auto rec_t1 = [&](auto& self, std::array<std::pair<double, double>, 3> box,
                        const std::vector<UBand>& act, int depth) -> void {
        ++total_nodes;
        if (dn_add(box[0].first, box[1].first) > S0) return;
        double rel_sp = 0.0;
        int best_i = 0;
        for (int i = 0; i < 3; ++i) {
          double w = (box[i].second - box[i].first) / sc[i];
          if (w > rel_sp) { rel_sp = w; best_i = i; }
        }
        std::vector<UBand> rem;
        for (const auto& ub : act) {
          if (check_T1_box(ub.u0, ub.u1, box[0].first, box[0].second, box[1].first, box[1].second,
                           box[2].first, box[2].second, kl, kh, V_cap, D0, S0, target_lo)) {
            continue;
          }
          if (rel_sp < 0.015 && (ub.u1 - ub.u0) > 1.2 * (1.0 + ub.u0) * rel_sp && (ub.u1 - ub.u0) > 5e-4) {
            double um = 0.5 * (ub.u0 + ub.u1);
            if (!check_T1_box(ub.u0, um, box[0].first, box[0].second, box[1].first, box[1].second,
                              box[2].first, box[2].second, kl, kh, V_cap, D0, S0, target_lo)) {
              rem.push_back({ub.u0, um});
            }
            if (!check_T1_box(um, ub.u1, box[0].first, box[0].second, box[1].first, box[1].second,
                              box[2].first, box[2].second, kl, kh, V_cap, D0, S0, target_lo)) {
              rem.push_back({um, ub.u1});
            }
          } else {
            rem.push_back(ub);
          }
        }
        if (rem.empty()) return;
        if (depth >= 30) {
          fail("T1 max depth reached at k_lo=" + std::to_string(kl) +
               " vb=(" + std::to_string(box[0].first) + "," + std::to_string(box[0].second) + ")" +
               " eb=(" + std::to_string(box[1].first) + "," + std::to_string(box[1].second) + ")" +
               " wc=(" + std::to_string(box[2].first) + "," + std::to_string(box[2].second) + ")" +
               " u=(" + std::to_string(rem[0].u0) + "," + std::to_string(rem[0].u1) + ")");
        }
        double mid = 0.5 * (box[best_i].first + box[best_i].second);
        auto bL = box, bR = box;
        bL[best_i].second = mid;
        bR[best_i].first = mid;
        self(self, bL, rem, depth + 1);
        self(self, bR, rem, depth + 1);
      };
      rec_t1(rec_t1, {{{0.0, S0}, {0.0, S0}, {0.0, V_cap}}}, u_list, 0);
    }

    // 1D) T2: 3D spatial tree on (vx, dv, ebc) in [0, V0] x [0, S0] x [0, S0] with adaptive u refinement
    {
      const std::array<double, 3> sc = {V0, S0, S0};
      auto rec_t2 = [&](auto& self, std::array<std::pair<double, double>, 3> box,
                        const std::vector<UBand>& act, int depth) -> void {
        ++total_nodes;
        if (dn_add(box[1].first, box[2].first) > S0) return;
        double rel_sp = 0.0;
        int best_i = 0;
        for (int i = 0; i < 3; ++i) {
          double w = (box[i].second - box[i].first) / sc[i];
          if (w > rel_sp) { rel_sp = w; best_i = i; }
        }
        std::vector<UBand> rem;
        for (const auto& ub : act) {
          if (check_T2_box(ub.u0, ub.u1, box[0].first, box[0].second, box[1].first, box[1].second,
                           box[2].first, box[2].second, kl, kh, D0, S0, target_lo)) {
            continue;
          }
          if (rel_sp < 0.015 && (ub.u1 - ub.u0) > 1.2 * (1.0 + ub.u0) * rel_sp && (ub.u1 - ub.u0) > 5e-4) {
            double um = 0.5 * (ub.u0 + ub.u1);
            if (!check_T2_box(ub.u0, um, box[0].first, box[0].second, box[1].first, box[1].second,
                              box[2].first, box[2].second, kl, kh, D0, S0, target_lo)) {
              rem.push_back({ub.u0, um});
            }
            if (!check_T2_box(um, ub.u1, box[0].first, box[0].second, box[1].first, box[1].second,
                              box[2].first, box[2].second, kl, kh, D0, S0, target_lo)) {
              rem.push_back({um, ub.u1});
            }
          } else {
            rem.push_back(ub);
          }
        }
        if (rem.empty()) return;
        if (depth >= 30) {
          fail("T2 max depth reached at k_lo=" + std::to_string(kl) +
               " vx=(" + std::to_string(box[0].first) + "," + std::to_string(box[0].second) + ")" +
               " dv=(" + std::to_string(box[1].first) + "," + std::to_string(box[1].second) + ")" +
               " ebc=(" + std::to_string(box[2].first) + "," + std::to_string(box[2].second) + ")" +
               " u=(" + std::to_string(rem[0].u0) + "," + std::to_string(rem[0].u1) + ")");
        }
        double mid = 0.5 * (box[best_i].first + box[best_i].second);
        auto bL = box, bR = box;
        bL[best_i].second = mid;
        bR[best_i].first = mid;
        self(self, bL, rem, depth + 1);
        self(self, bR, rem, depth + 1);
      };
      rec_t2(rec_t2, {{{0.0, V0}, {0.0, S0}, {0.0, S0}}}, u_list, 0);
    }
  }

  std::cout << "Exterior regime PASSED (k_bands=" << g.exterior_k_bands.size()
            << ", max_deep=" << std::fixed << std::setprecision(4) << max_deep
            << ", nodes=" << total_nodes << ")\n";
  return total_nodes;
}

uint64_t verify_compact_range(const GridData& g, size_t idx_begin, size_t idx_end,
                              const std::string& label, double target_lo) {
  const double D0 = up_div_pos(static_cast<double>(g.d0_num), static_cast<double>(g.d0_den));
  const auto u_list = make_u_list(g);
  const size_t num_bands = idx_end - idx_begin;
  std::vector<uint64_t> per_band_nodes(num_bands, 0);
  std::atomic<size_t> next_offset{0};

  auto run_band = [&](size_t bi) -> uint64_t {
    auto [kl, kh] = g.compact_k_bands[bi];
    if (kh != kl && static_cast<double>(kl) <= D0) {
      fail("non-singleton compact_k_bands entry must satisfy k_lo > D0");
    }
    double x_max = (kh > 0) ? std::min(D0, 2.0 * static_cast<double>(kh)) : D0;
    double y_max = (kh > 0) ? std::min(D0, static_cast<double>(kh)) : D0;
    const std::array<double, 4> sc = {x_max, 2.0 * y_max, x_max, y_max};

    uint64_t band_nodes = 0;
    auto rec_cmp = [&](auto& self, std::array<std::pair<double, double>, 4> box,
                       const std::vector<UBand>& act, int depth) -> void {
      ++band_nodes;
      double xb0 = box[0].first, xb1 = box[0].second;
      double yb0 = box[1].first, yb1 = box[1].second;
      double xc0 = box[2].first, xc1 = box[2].second;
      double yc0 = box[3].first, yc1 = box[3].second;

      double yb_lo_abs = (yb0 <= 0.0 && 0.0 <= yb1) ? 0.0 : std::min(std::abs(yb0), std::abs(yb1));
      double yb_hi_abs = std::max(std::abs(yb0), std::abs(yb1));
      double db0_sq = dn_add(dn_mul_nn(xb0, xb0), dn_mul_nn(yb_lo_abs, yb_lo_abs));
      double dc0_sq = dn_add(dn_mul_nn(xc0, xc0), dn_mul_nn(yc0, yc0));
      double dc1_sq = up_add(up_mul_nn(xc1, xc1), up_mul_nn(yc1, yc1));
      if (db0_sq > dc1_sq || dn_sqrt(dc0_sq) > D0) return;
      if (xb1 <= 0.0 && yb_lo_abs > 0.0) return;
      if (xc1 <= 0.0 && yc0 > 0.0) return;

      int k_eff = kl;
      if (xb1 > 0.0) {
        double kn_b = dn_div_pos(db0_sq, up_mul_nn(2.0, xb1));
        if (kn_b > static_cast<double>(k_eff)) k_eff = static_cast<int>(std::ceil(kn_b));
      }
      if (xc1 > 0.0) {
        double kn_c = dn_div_pos(dc0_sq, up_mul_nn(2.0, xc1));
        if (kn_c > static_cast<double>(k_eff)) k_eff = static_cast<int>(std::ceil(kn_c));
      }
      if (kh > 0 && k_eff > kh) return;

      if (kh > 0) {
        double kh_d = static_cast<double>(kh);
        double b_rx_lo = (xb0 <= kh_d && kh_d <= xb1) ? 0.0 : std::max(dn_sub(xb0, kh_d), dn_sub(kh_d, xb1));
        if (b_rx_lo < 0.0) b_rx_lo = 0.0;
        if (dn_add(dn_mul_nn(b_rx_lo, b_rx_lo), dn_mul_nn(yb_lo_abs, yb_lo_abs)) > up_mul_nn(kh_d, kh_d)) return;
        double c_rx_lo = (xc0 <= kh_d && kh_d <= xc1) ? 0.0 : std::max(dn_sub(xc0, kh_d), dn_sub(kh_d, xc1));
        if (c_rx_lo < 0.0) c_rx_lo = 0.0;
        if (dn_add(dn_mul_nn(c_rx_lo, c_rx_lo), dn_mul_nn(yc0, yc0)) > up_mul_nn(kh_d, kh_d)) return;
      }

      double rel_sp = 0.0;
      int best_i = 0;
      for (int i = 0; i < 4; ++i) {
        double w = (box[i].second - box[i].first) / sc[i];
        if (w > rel_sp) { rel_sp = w; best_i = i; }
      }

      if (band_nodes > 200000) {
        fail("Compact node budget exceeded in " + label + " at k_lo=" + std::to_string(kl) +
             " xb=(" + std::to_string(xb0) + "," + std::to_string(xb1) + ")" +
             " yb=(" + std::to_string(yb0) + "," + std::to_string(yb1) + ")" +
             " xc=(" + std::to_string(xc0) + "," + std::to_string(xc1) + ")" +
             " yc=(" + std::to_string(yc0) + "," + std::to_string(yc1) + ")" +
             " u=(" + std::to_string(act[0].u0) + "," + std::to_string(act[0].u1) + ")");
      }

      double db0 = dn_sqrt(db0_sq), db1 = up_hypot(xb1, yb_hi_abs);
      double dc0 = dn_sqrt(dc0_sq), dc1 = up_sqrt(dc1_sq);
      // Enforce the domain ordering |w_b| <= |w_c| of BoundedCubicResolventCoverHolds:
      db1 = std::min(db1, dc1);
      dc0 = std::max(dc0, db0);
      double dx_lo = (xb1 < xc0) ? dn_sub(xc0, xb1) : ((xc1 < xb0) ? dn_sub(xb0, xc1) : 0.0);
      double dy_lo = (yb1 < yc0) ? dn_sub(yc0, yb1) : ((yc1 < yb0) ? dn_sub(yb0, yc1) : 0.0);
      double dbc0 = dn_hypot(dx_lo, dy_lo);
      double dbc1 = up_hypot(std::max(up_sub(xb1, xc0), up_sub(xc1, xb0)),
                             std::max(up_sub(yb1, yc0), up_sub(yc1, yb0)));
      double two_kl = dn_mul_nn(2.0, static_cast<double>(k_eff));
      double vb0 = std::max(0.0, dn_sub(xb0, up_div_pos(up_mul_nn(db1, db1), two_kl)));
      double vc0 = std::max(0.0, dn_sub(xc0, up_div_pos(up_mul_nn(dc1, dc1), two_kl)));
      double kl_d = static_cast<double>(k_eff);
      double vb1 = (xb1 <= kl_d) ? xb1 : up_sub(kl_d, yb_lo_abs);
      double vc1 = (xc1 <= kl_d) ? xc1 : up_sub(kl_d, yc0);
      if (vb1 < vb0) vb1 = vb0;
      if (vc1 < vc0) vc1 = vc0;

      // Fast scalar metric pre-filter + large-u HG pre-filter across active u_bands:
      std::vector<UBand> surv;
      surv.reserve(act.size());
      for (const auto& ub : act) {
        double u0 = ub.u0, u1 = ub.u1;
        bool ok = false;
        if (u0 >= 2.0) {
          double ya_hi = ya_band_hi(k_eff, u0);
          for (auto [sf, tf] : std::array<std::pair<double, double>, 2>{{{0.75, 0.88}, {0.92, 1.05}}}) {
            double s = dn_mul_nn(sf, u1), tau = dn_mul_nn(tf, u1), w = up_add(u1, s);
            double r_za = up_hypot(w, tau), r_zb = up_add(r_za, db1), r_zc = up_add(r_za, dc1);
            double R_ov = up_div_pos(up_mul_nn(r_za, up_mul_nn(r_zb, r_zc)), dn_mul_nn(s, dn_mul_nn(2.0, tau)));
            double phi = up_mul_nn(up_add(1.0, up_mul_nn(0.5, r_zc)), ya_hi);
            double psi = up_mul_nn(up_add(1.0, up_add(up_mul_nn(2.0, up_add(w, dc1)),
                                                      up_mul_nn(0.5, up_mul_nn(r_zc, r_zc)))), ya_hi);
            if (up_add(psi, up_mul_nn(2.0, up_mul_nn(phi, R_ov))) <= target_lo) { ok = true; break; }
          }
        }
        if (!ok && metric_compact_box_hi(u0, u1, vb0, vb1, vc0, vc1, db0, db1, dc0, dc1, dbc0, dbc1,
                                         k_eff, kh, target_lo)) {
          ok = true;
        }
        if (!ok) surv.push_back(ub);
      }
      if (surv.empty()) return;

      double diam_hi = up_add(up_hypot(xb1 - xb0, yb1 - yb0), up_hypot(xc1 - xc0, yc1 - yc0));
      std::vector<UBand> rem;
      if (diam_hi > 3.6 && (db0 < 0.3 || dc0 < 0.3 || dbc0 < 0.3)) {
        rem = std::move(surv);
      } else {
        CompactBoxPrecomp P = precompute_compact_box(xb0, xb1, yb0, yb1, xc0, xc1, yc0, yc1, k_eff, kh);
        if (!P.has_lag && !P.has_cent && !P.p21[0].valid && !P.p21[1].valid && !P.p21[2].valid) {
          rem = std::move(surv);
        } else {
          for (const auto& ub : surv) {
            if (check_compact_u_band(P, ub.u0, ub.u1, target_lo)) continue;
            if (rel_sp < 0.015 && (ub.u1 - ub.u0) > 1.2 * (1.0 + ub.u0) * rel_sp && (ub.u1 - ub.u0) > 5e-4) {
              double um = 0.5 * (ub.u0 + ub.u1);
              bool ok1 = metric_compact_box_hi(ub.u0, um, vb0, vb1, vc0, vc1, db0, db1, dc0, dc1, dbc0, dbc1, k_eff, kh, target_lo) ||
                         check_compact_u_band(P, ub.u0, um, target_lo);
              bool ok2 = metric_compact_box_hi(um, ub.u1, vb0, vb1, vc0, vc1, db0, db1, dc0, dc1, dbc0, dbc1, k_eff, kh, target_lo) ||
                         check_compact_u_band(P, um, ub.u1, target_lo);
              if (!ok1) rem.push_back({ub.u0, um});
              if (!ok2) rem.push_back({um, ub.u1});
            } else {
              rem.push_back(ub);
            }
          }
        }
      }
      if (rem.empty()) return;
      if (depth >= 38) {
        fail("Compact max depth reached in " + label + " at k_lo=" + std::to_string(kl) +
             " xb=(" + std::to_string(xb0) + "," + std::to_string(xb1) + ")" +
             " yb=(" + std::to_string(yb0) + "," + std::to_string(yb1) + ")" +
             " xc=(" + std::to_string(xc0) + "," + std::to_string(xc1) + ")" +
             " yc=(" + std::to_string(yc0) + "," + std::to_string(yc1) + ")" +
             " u=(" + std::to_string(rem[0].u0) + "," + std::to_string(rem[0].u1) + ")");
      }
      double mid = 0.5 * (box[best_i].first + box[best_i].second);
      auto bL = box, bR = box;
      bL[best_i].second = mid;
      bR[best_i].first = mid;
      self(self, bL, rem, depth + 1);
      self(self, bR, rem, depth + 1);
    };

    rec_cmp(rec_cmp, {{{0.0, x_max}, {-y_max, y_max}, {0.0, x_max}, {0.0, y_max}}}, u_list, 0);
    return band_nodes;
  };

  unsigned hw = std::thread::hardware_concurrency();
  unsigned n_threads = std::max(1u, std::min({hw == 0 ? 2u : hw, 8u, static_cast<unsigned>(num_bands)}));
  std::vector<std::thread> workers;
  workers.reserve(n_threads);
  for (unsigned tid = 0; tid < n_threads; ++tid) {
    workers.emplace_back([&]() {
      verify_ieee754_rounding(); // Thread-local FPU rounding mode MUST be set & verified on every thread!
      while (true) {
        size_t off = next_offset.fetch_add(1, std::memory_order_relaxed);
        if (off >= num_bands) break;
        per_band_nodes[off] = run_band(idx_begin + off);
      }
    });
  }
  for (auto& th : workers) th.join();
  verify_ieee754_rounding();

  uint64_t total_nodes = 0;
  for (uint64_t cnt : per_band_nodes) total_nodes += cnt;

  std::cout << "Compact regime " << label << " PASSED (bands=" << num_bands
            << ", nodes=" << total_nodes << ")\n";
  return total_nodes;
}

} // namespace

int main(int argc, char** argv) {
  verify_ieee754_rounding();

  if (argc < 2) {
    fail("usage: verify <grid.json> [--part <all|exterior|compact-a|compact-b|compact-c|compact-d|compact-e>] [--tamper-*]");
  }

  std::string grid_path = argv[1];
  std::string part = "all";
  std::string tamper_target;
  int tamper_drop_u = -1;
  int tamper_drop_k = -1;
  int64_t tamper_d0 = -1;

  for (int i = 2; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg == "--part" && i + 1 < argc) {
      part = argv[++i];
    } else if (arg == "--tamper-overclaim-target" && i + 1 < argc) {
      tamper_target = argv[++i];
    } else if (arg == "--tamper-drop-u-band" && i + 1 < argc) {
      tamper_drop_u = std::stoi(argv[++i]);
    } else if (arg == "--tamper-drop-k-band" && i + 1 < argc) {
      tamper_drop_k = std::stoi(argv[++i]);
    } else if (arg == "--tamper-d0" && i + 1 < argc) {
      tamper_d0 = std::stoll(argv[++i]);
    } else {
      fail("unknown argument: " + arg);
    }
  }

  GridData g = load_grid(grid_path);

  if (!tamper_target.empty()) {
    size_t sl = tamper_target.find('/');
    if (sl == std::string::npos) fail("expected num/den for --tamper-overclaim-target");
    g.target_num = std::stoll(tamper_target.substr(0, sl));
    g.target_den = std::stoll(tamper_target.substr(sl + 1));
  }
  if (tamper_drop_u >= 0 && static_cast<size_t>(tamper_drop_u) < g.u_bands.size()) {
    g.u_bands.erase(g.u_bands.begin() + tamper_drop_u);
  }
  if (tamper_drop_k >= 0 && static_cast<size_t>(tamper_drop_k) < g.compact_k_bands.size()) {
    g.compact_k_bands.erase(g.compact_k_bands.begin() + tamper_drop_k);
  }
  if (tamper_d0 > 0) {
    g.d0_num = tamper_d0;
    g.d0_den = 1;
  }

  validate_grid_invariants(g);

  // Lower bound on target (for 27/4 = 6.75, exact in binary64):
  double target_lo = dn_div_pos(static_cast<double>(g.target_num), static_cast<double>(g.target_den));

  // Partition of compact_k_bands (49 total):
  //   compact-a: indices  0..10  (k = 3..12, 10 bands)
  //   compact-b: indices 10..22  (k = 13..24, 12 bands)
  //   compact-c: indices 22..34  (k = 25..36, 12 bands)
  //   compact-d: indices 34..42  ([37,39]..[77,90], 8 bands)
  //   compact-e: indices 42..49  ([91,110]..[681,-1], 7 bands)
  if (g.compact_k_bands.size() != 49) {
    fail("expected 49 compact_k_bands");
  }

  uint64_t total_nodes = 0;
  if (part == "all" || part == "exterior") {
    total_nodes += verify_exterior(g, target_lo);
  }
  if (part == "all" || part == "compact-a") {
    total_nodes += verify_compact_range(g, 0, 10, "compact-a", target_lo);
  }
  if (part == "all" || part == "compact-b") {
    total_nodes += verify_compact_range(g, 10, 22, "compact-b", target_lo);
  }
  if (part == "all" || part == "compact-c") {
    total_nodes += verify_compact_range(g, 22, 34, "compact-c", target_lo);
  }
  if (part == "all" || part == "compact-d") {
    total_nodes += verify_compact_range(g, 34, 42, "compact-d", target_lo);
  }
  if (part == "all" || part == "compact-e") {
    total_nodes += verify_compact_range(g, 42, 49, "compact-e", target_lo);
  }
  if (part != "all" && part != "exterior" && part != "compact-a" && part != "compact-b" &&
      part != "compact-c" && part != "compact-d" && part != "compact-e") {
    fail("unknown --part: " + part);
  }

  std::cout << "CPP_IEEE754_CERTIFIED: BoundedCubicResolventCoverHolds <= "
            << g.target_num << "/" << g.target_den
            << " (part=" << part << ", total_nodes=" << total_nodes << ")\n";
  return 0;
}
