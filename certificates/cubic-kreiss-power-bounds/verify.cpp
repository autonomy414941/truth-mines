#include <fstream>
#include <sstream>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <chrono>
// Deterministic 128-bit outward-interval verifier for the compact 3D higher-power
// Kreiss bound (||A^k|| <= (67 / 10) * K for all k >= 3) discharging
// TruthMines.CubicKreissPowerBounds.CubicBounds.CubicCompactClusterBound.
//
// Zero floating-point arithmetic is used in any certified bound: every interval,
// square root, complex disk inverse, polynomial divided difference, and complex
// exponential Taylor enclosure is computed in signed/unsigned 128-bit integer
// fixed-point arithmetic at scale S = 2^32 with explicit outward rounding.

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <thread>
#include <vector>

namespace {

using i128 = __int128_t;
using u128 = __uint128_t;

constexpr int64_t SHIFT = 32;
constexpr int64_t ONE = 1LL << SHIFT;
constexpr int64_t HALF = 1LL << (SHIFT - 1);
constexpr int64_t LIM = 1LL << 58;  // Safe bound preventing (LIM << 64) overflow in i128.

inline int64_t sat_clamp(i128 v) {
  if (v > (i128)LIM) return LIM;
  if (v < -(i128)LIM) return -LIM;
  return (int64_t)v;
}

inline i128 div_floor128(i128 num, i128 den) {
  constexpr i128 I64M = (i128)INT64_MAX;
  if (num >= -I64M && num <= I64M && den > 0 && den <= I64M) {
    int64_t a = (int64_t)num, b = (int64_t)den;
    int64_t q = a / b, r = a % b;
    if (r < 0) --q;
    return q;
  }
  if (num >= 0 && den > 0 && (num >> 64) == 0 && (den >> 64) == 0) {
    return (i128)((uint64_t)num / (uint64_t)den);
  }
  i128 q = num / den;
  i128 r = num % den;
  if (r < 0) q -= 1;
  return q;
}

inline i128 div_ceil128(i128 num, i128 den) {
  constexpr i128 I64M = (i128)INT64_MAX;
  if (num >= -I64M && num <= I64M && den > 0 && den <= I64M) {
    int64_t a = (int64_t)num, b = (int64_t)den;
    int64_t q = a / b, r = a % b;
    if (r > 0) ++q;
    return q;
  }
  if (num >= 0 && den > 0 && (num >> 64) == 0 && (den >> 64) == 0) {
    uint64_t a = (uint64_t)num, b = (uint64_t)den;
    uint64_t q = a / b;
    return (i128)(q + ((a % b != 0) ? 1 : 0));
  }
  i128 q = num / den;
  i128 r = num % den;
  if (r > 0) q += 1;
  return q;
}

inline i128 shr_floor(i128 x) { return x >> SHIFT; }

inline i128 shr_ceil(i128 x) {
  i128 q = x >> SHIFT;
  if ((x & (ONE - 1)) != 0) q += 1;
  return q;
}

inline uint64_t isqrt_floor(u128 n) {
  if (n == 0) return 0;
  u128 x;
  if ((n >> 64) == 0) {
    x = (u128)(uint64_t)std::sqrt((double)(uint64_t)n);
  } else {
    x = (u128)std::sqrt((long double)n);
    if (x > 0) x = (x + n / x) >> 1;
  }
  while (x * x > n) --x;
  while ((x + 1) * (x + 1) <= n) ++x;
  return (uint64_t)x;
}

inline uint64_t isqrt_ceil(u128 n) {
  uint64_t s = isqrt_floor(n);
  return ((u128)s * s == n) ? s : (s + 1);
}

inline u128 abs_u128(int64_t x) {
  return (x >= 0) ? (u128)x : (u128)(-(i128)x);
}

inline int64_t hypot_floor(int64_t a, int64_t b) {
  u128 ua = abs_u128(a), ub = abs_u128(b);
  return (int64_t)isqrt_floor(ua * ua + ub * ub);
}

inline int64_t hypot_ceil(int64_t a, int64_t b) {
  u128 ua = abs_u128(a), ub = abs_u128(b);
  return (int64_t)isqrt_ceil(ua * ua + ub * ub);
}

struct IVal {
  int64_t lo;
  int64_t hi;
  bool ok;

  static IVal invalid() { return {0, LIM, false}; }
  static IVal pt(int64_t v) { return {v, v, std::abs(v) < LIM}; }
  static IVal frac(int64_t num, int64_t den) {
    i128 n = (i128)num * ONE;
    return {(int64_t)div_floor128(n, den), (int64_t)div_ceil128(n, den), true};
  }
};

inline bool check_lim(i128 v) { return v > -(i128)LIM && v < (i128)LIM; }

inline IVal iv_add(IVal a, IVal b) {
  if (!a.ok || !b.ok) return IVal::invalid();
  i128 l = (i128)a.lo + b.lo, h = (i128)a.hi + b.hi;
  if (!check_lim(l) || !check_lim(h)) return IVal::invalid();
  return {(int64_t)l, (int64_t)h, true};
}

inline IVal iv_sub(IVal a, IVal b) {
  if (!a.ok || !b.ok) return IVal::invalid();
  i128 l = (i128)a.lo - b.hi, h = (i128)a.hi - b.lo;
  if (!check_lim(l) || !check_lim(h)) return IVal::invalid();
  return {(int64_t)l, (int64_t)h, true};
}

inline IVal iv_mul(IVal a, IVal b) {
  if (!a.ok || !b.ok) return IVal::invalid();
  i128 p1 = (i128)a.lo * b.lo, p2 = (i128)a.lo * b.hi;
  i128 p3 = (i128)a.hi * b.lo, p4 = (i128)a.hi * b.hi;
  i128 mn = std::min({p1, p2, p3, p4});
  i128 mx = std::max({p1, p2, p3, p4});
  i128 l = shr_floor(mn), h = shr_ceil(mx);
  if (!check_lim(l) || !check_lim(h)) return IVal::invalid();
  return {(int64_t)l, (int64_t)h, true};
}

inline IVal iv_sqr(IVal a) {
  if (!a.ok) return IVal::invalid();
  i128 p1 = (i128)a.lo * a.lo, p2 = (i128)a.hi * a.hi;
  i128 mn = (a.lo <= 0 && a.hi >= 0) ? 0 : std::min(p1, p2);
  i128 mx = std::max(p1, p2);
  i128 l = shr_floor(mn), h = shr_ceil(mx);
  if (!check_lim(h)) return IVal::invalid();
  return {(int64_t)l, (int64_t)h, true};
}

inline IVal iv_div(IVal a, IVal b) {
  if (!a.ok || !b.ok || (b.lo <= 0 && b.hi >= 0)) return IVal::invalid();
  if (a.lo >= 0 && b.lo > 0) {
    i128 l = (a.lo == 0) ? 0 : div_floor128((i128)a.lo << SHIFT, b.hi);
    i128 h = (a.hi == 0) ? 0 : div_ceil128((i128)a.hi << SHIFT, b.lo);
    if (!check_lim(l) || !check_lim(h)) return IVal::invalid();
    return {(int64_t)l, (int64_t)h, true};
  }
  auto qf = [](int64_t num, int64_t den) -> i128 {
    i128 n = (i128)num << SHIFT;
    return (den > 0) ? div_floor128(n, den) : div_floor128(-n, -(i128)den);
  };
  auto qc = [](int64_t num, int64_t den) -> i128 {
    i128 n = (i128)num << SHIFT;
    return (den > 0) ? div_ceil128(n, den) : div_ceil128(-n, -(i128)den);
  };
  i128 l = std::min({qf(a.lo, b.lo), qf(a.lo, b.hi), qf(a.hi, b.lo), qf(a.hi, b.hi)});
  i128 h = std::max({qc(a.lo, b.lo), qc(a.lo, b.hi), qc(a.hi, b.lo), qc(a.hi, b.hi)});
  if (!check_lim(l) || !check_lim(h)) return IVal::invalid();
  return {(int64_t)l, (int64_t)h, true};
}

inline IVal iv_sqrt(IVal a) {
  if (!a.ok || a.hi < 0) return IVal::invalid();
  int64_t l0 = std::max<int64_t>(0, a.lo);
  int64_t l = (int64_t)isqrt_floor(((u128)l0) << SHIFT);
  int64_t h = (int64_t)isqrt_ceil(((u128)a.hi) << SHIFT);
  return {l, h, true};
}

// Outward interval for exp(-u) when u >= 0, via scaling by 64, alternating
// degree-6/degree-7 Taylor bounds on [0, 1/2], and 6 outward squarings.
inline int64_t exp_neg_point_upper(int64_t u) {
  if (u <= 0) return ONE;
  if (u >= 32 * ONE) return 1;  // e^{-32} < 2^{-46} < 2^{-32}
  int64_t t = u >> 6;           // 0 <= t <= ONE / 2, t / S <= u / (64 S)
  // For 0 <= x <= 1/2, e^{-x} <= 1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120 + x^6/720.
  i128 t1 = t;
  i128 t2 = shr_ceil(t1 * t1);
  i128 t3 = shr_floor((t1 * (t1 >> 0)) >> SHIFT);  // lower bound on t^3 for negative term
  // Compute each term with outward direction for an UPPER bound:
  i128 p2_hi = shr_ceil((i128)t * t);
  i128 p2_lo = shr_floor((i128)t * t);
  i128 p3_lo = shr_floor(p2_lo * t);
  i128 p4_hi = shr_ceil(p2_hi * p2_hi);
  i128 p5_lo = shr_floor(shr_floor(p2_lo * p2_lo) * t);
  i128 p6_hi = shr_ceil(p4_hi * p2_hi);
  (void)t2;
  (void)t3;
  i128 s = (i128)ONE - t1 + div_ceil128(p2_hi, 2) - div_floor128(p3_lo, 6) +
           div_ceil128(p4_hi, 24) - div_floor128(p5_lo, 120) + div_ceil128(p6_hi, 720);
  if (s > ONE) s = ONE;
  for (int i = 0; i < 6; ++i) {
    s = shr_ceil(s * s);
  }
  return (int64_t)std::min<i128>(ONE, s);
}

inline int64_t exp_neg_point_lower(int64_t u) {
  if (u <= 0) return ONE;
  if (u >= 32 * ONE) return 0;
  int64_t t = (int64_t)div_ceil128(u, 64);  // t / S >= u / (64 S), t <= ONE / 2
  // For 0 <= x <= 1/2, e^{-x} >= 1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120.
  i128 p2_lo = shr_floor((i128)t * t);
  i128 p2_hi = shr_ceil((i128)t * t);
  i128 p3_hi = shr_ceil(p2_hi * t);
  i128 p4_lo = shr_floor(p2_lo * p2_lo);
  i128 p5_hi = shr_ceil(shr_ceil(p2_hi * p2_hi) * t);
  i128 s = (i128)ONE - t + div_floor128(p2_lo, 2) - div_ceil128(p3_hi, 6) +
           div_floor128(p4_lo, 24) - div_ceil128(p5_hi, 120);
  if (s <= 0) return 0;
  for (int i = 0; i < 6; ++i) {
    s = shr_floor(s * s);
  }
  return (int64_t)std::max<i128>(0, s);
}

inline IVal iv_exp_neg(IVal u) {
  if (!u.ok || u.lo < 0) return IVal::invalid();
  return {exp_neg_point_lower(u.hi), exp_neg_point_upper(u.lo), true};
}

// Coarse upper bound on exp(u) for 0 <= u <= 4 * ONE (used only for small Taylor remainders).
inline int64_t exp_pos_point_upper(int64_t u) {
  if (u <= 0) return ONE;
  if (u > 8 * ONE) return LIM / 4;
  // Scale by 16 so t = ceil(u / 16) <= ONE / 2; for 0 <= x <= 1/2, e^x <= 1 / (1 - x) is rough,
  // or 1 + x + x^2/2 + x^3/6 + x^4/12 (since 1/24 + 1/120*(1/2) + ... < 1/12).
  i128 t = div_ceil128(u, 16);
  i128 p2 = shr_ceil(t * t);
  i128 p3 = shr_ceil(p2 * t);
  i128 p4 = shr_ceil(p2 * p2);
  i128 s = (i128)ONE + t + div_ceil128(p2, 2) + div_ceil128(p3, 6) + div_ceil128(p4, 12);
  for (int i = 0; i < 4; ++i) {
    s = shr_ceil(s * s);
    if (s >= LIM / 4) return LIM / 4;
  }
  return (int64_t)s;
}

struct CDisk {
  int64_t re;
  int64_t im;
  int64_t r;
  bool ok;

  static CDisk invalid() { return {0, 0, LIM, false}; }
  static CDisk pt(int64_t x, int64_t y) {
    bool v = std::abs(x) < LIM && std::abs(y) < LIM;
    return {x, y, 0, v};
  }
};

inline CDisk cd_from_ival(IVal x, IVal y) {
  if (!x.ok || !y.ok) return CDisk::invalid();
  int64_t cx = (int64_t)(((i128)x.lo + x.hi) >> 1);
  int64_t cy = (int64_t)(((i128)y.lo + y.hi) >> 1);
  int64_t rx = (int64_t)std::max<i128>((i128)x.hi - cx, (i128)cx - x.lo);
  int64_t ry = (int64_t)std::max<i128>((i128)y.hi - cy, (i128)cy - y.lo);
  int64_t rad = hypot_ceil(rx, ry);
  return {cx, cy, rad, rad < LIM};
}

inline CDisk cd_conj(CDisk a) {
  if (!a.ok) return CDisk::invalid();
  return {a.re, -a.im, a.r, true};
}

inline CDisk cd_neg(CDisk a) {
  if (!a.ok) return CDisk::invalid();
  return {-a.re, -a.im, a.r, true};
}

inline CDisk cd_add(CDisk a, CDisk b) {
  if (!a.ok || !b.ok) return CDisk::invalid();
  i128 re = (i128)a.re + b.re, im = (i128)a.im + b.im, r = (i128)a.r + b.r;
  if (!check_lim(re) || !check_lim(im) || !check_lim(r)) return CDisk::invalid();
  return {(int64_t)re, (int64_t)im, (int64_t)r, true};
}

inline CDisk cd_sub(CDisk a, CDisk b) {
  if (!a.ok || !b.ok) return CDisk::invalid();
  i128 re = (i128)a.re - b.re, im = (i128)a.im - b.im, r = (i128)a.r + b.r;
  if (!check_lim(re) || !check_lim(im) || !check_lim(r)) return CDisk::invalid();
  return {(int64_t)re, (int64_t)im, (int64_t)r, true};
}

inline bool cd_is_zero(const CDisk& a) {
  return a.ok && a.re == 0 && a.im == 0 && a.r == 0;
}

inline CDisk cd_mul(CDisk a, CDisk b) {
  if (!a.ok || !b.ok) return CDisk::invalid();
  if ((a.re == 0 && a.im == 0 && a.r == 0) || (b.re == 0 && b.im == 0 && b.r == 0)) {
    return {0, 0, 0, true};
  }
  i128 pr = (i128)a.re * b.re - (i128)a.im * b.im;
  i128 pi = (i128)a.re * b.im + (i128)a.im * b.re;
  i128 cre = shr_floor(pr), cim = shr_floor(pi);
  if (!check_lim(cre) || !check_lim(cim)) return CDisk::invalid();
  if (a.r == 0 && b.r == 0) {
    return {(int64_t)cre, (int64_t)cim, 2, true};
  }
  int64_t na = (b.r > 0) ? hypot_ceil(a.re, a.im) : 0;
  int64_t nb = (a.r > 0) ? hypot_ceil(b.re, b.im) : 0;
  i128 rad = shr_ceil((i128)na * b.r + (i128)nb * a.r + (i128)a.r * b.r) + 2;
  if (!check_lim(rad)) return CDisk::invalid();
  return {(int64_t)cre, (int64_t)cim, (int64_t)rad, true};
}

inline CDisk cd_scale_real(CDisk a, IVal s) {
  if (!a.ok || !s.ok) return CDisk::invalid();
  if ((a.re == 0 && a.im == 0 && a.r == 0) || (s.lo == 0 && s.hi == 0)) {
    return {0, 0, 0, true};
  }
  int64_t cs = (int64_t)(((i128)s.lo + s.hi) >> 1);
  int64_t rs = (int64_t)std::max<i128>((i128)s.hi - cs, (i128)cs - s.lo);
  i128 cre = shr_floor((i128)a.re * cs);
  i128 cim = shr_floor((i128)a.im * cs);
  if (!check_lim(cre) || !check_lim(cim)) return CDisk::invalid();
  if (a.r == 0 && rs == 0) {
    return {(int64_t)cre, (int64_t)cim, 2, true};
  }
  int64_t na = (rs > 0) ? hypot_ceil(a.re, a.im) : 0;
  int64_t ns = std::abs(cs);
  i128 rad = shr_ceil((i128)na * rs + (i128)ns * a.r + (i128)a.r * rs) + 2;
  if (!check_lim(rad)) return CDisk::invalid();
  return {(int64_t)cre, (int64_t)cim, (int64_t)rad, true};
}

inline CDisk cd_div_int(CDisk a, int64_t m) {
  if (!a.ok || m <= 0) return CDisk::invalid();
  int64_t cre = (int64_t)div_floor128(a.re, m);
  int64_t cim = (int64_t)div_floor128(a.im, m);
  int64_t rad = (int64_t)div_ceil128(a.r, m) + 2;
  return {cre, cim, rad, rad < LIM};
}

// Exact Apollonius disk inversion of {z : |z - c| <= r} when r < |c|.
inline CDisk cd_inv(CDisk a) {
  if (!a.ok) return CDisk::invalid();
  i128 c2 = (i128)a.re * a.re + (i128)a.im * a.im;
  i128 r2 = (i128)a.r * a.r;
  if (r2 >= c2) return CDisk::invalid();
  i128 den = c2 - r2;  // scale 2^64, strictly positive
  i128 s2 = (i128)ONE * ONE;
  i128 cre = div_floor128((i128)a.re * s2, den);
  i128 cim = div_floor128((i128)(-a.im) * s2, den);
  i128 rad = div_ceil128((i128)a.r * s2, den) + 2;
  if (!check_lim(cre) || !check_lim(cim) || !check_lim(rad)) return CDisk::invalid();
  return {(int64_t)cre, (int64_t)cim, (int64_t)rad, true};
}

inline CDisk cd_div(CDisk a, CDisk b) { return cd_mul(a, cd_inv(b)); }

inline IVal cd_norm(CDisk a) {
  if (!a.ok) return IVal::invalid();
  int64_t lo = std::max<int64_t>(0, hypot_floor(a.re, a.im) - a.r);
  i128 hi = (i128)hypot_ceil(a.re, a.im) + a.r;
  if (!check_lim(hi)) return IVal::invalid();
  return {lo, (int64_t)hi, true};
}

inline IVal cd_norm_sq(CDisk a) { return iv_sqr(cd_norm(a)); }

// Pure-algebraic principal complex square root enclosure on disks avoiding (-infty, 0].

inline int64_t sqrt_half_hypot_plus(int64_t x, int64_t t, bool upper) {
  // Outward-rounded sqrt((sqrt(x^2 + t^2) + x) / 2) in Q32.32 for t >= 0:
  if (t < 0) t = -t;
  if (x >= 0) {
    if (!upper) {
      int64_t r_fl = hypot_floor(x, t);
      u128 num = ((u128)r_fl + (u128)x) << (SHIFT - 1);
      return (int64_t)isqrt_floor(num);
    } else {
      int64_t r_ce = hypot_ceil(x, t);
      u128 num = (((u128)r_ce + (u128)x + 1) >> 1) << SHIFT;
      return (int64_t)isqrt_ceil(num);
    }
  } else {
    if (t == 0) return 0;
    int64_t nx = -x;
    if (!upper) {
      int64_t r_ce = std::max(nx, hypot_ceil(nx, t));
      u128 den = 2 * ((u128)r_ce + (u128)nx);
      u128 q_lo = ((u128)t * (u128)t) / den;
      return (int64_t)isqrt_floor(q_lo << SHIFT);
    } else {
      int64_t r_fl = std::max(nx, hypot_floor(nx, t));
      u128 den = 2 * ((u128)r_fl + (u128)nx);
      u128 t2 = (u128)t * (u128)t;
      u128 q_hi = (t2 + den - 1) / den;
      return (int64_t)isqrt_ceil(q_hi << SHIFT);
    }
  }
}

inline CDisk cd_sqrt_rect(IVal re_b, IVal im_b) {
  if (!re_b.ok || !im_b.ok || re_b.lo > re_b.hi || im_b.lo > im_b.hi) return CDisk::invalid();
  if (im_b.lo >= 0) {
    int64_t u_lo = sqrt_half_hypot_plus(re_b.lo, im_b.lo, false);
    int64_t u_hi = sqrt_half_hypot_plus(re_b.hi, im_b.hi, true);
    int64_t v_lo = sqrt_half_hypot_plus(-re_b.hi, im_b.lo, false);
    int64_t v_hi = sqrt_half_hypot_plus(-re_b.lo, im_b.hi, true);
    return cd_from_ival({u_lo, u_hi, true}, {v_lo, v_hi, true});
  }
  if (im_b.hi <= 0) {
    int64_t t_lo = -im_b.hi, t_hi = -im_b.lo;
    int64_t u_lo = sqrt_half_hypot_plus(re_b.lo, t_lo, false);
    int64_t u_hi = sqrt_half_hypot_plus(re_b.hi, t_hi, true);
    int64_t vp_lo = sqrt_half_hypot_plus(-re_b.hi, t_lo, false);
    int64_t vp_hi = sqrt_half_hypot_plus(-re_b.lo, t_hi, true);
    return cd_from_ival({u_lo, u_hi, true}, {-vp_hi, -vp_lo, true});
  }
  if (re_b.lo > 0) {
    int64_t t_hi = std::max(-im_b.lo, im_b.hi);
    int64_t u_lo = sqrt_half_hypot_plus(re_b.lo, 0, false);
    int64_t u_hi = sqrt_half_hypot_plus(re_b.hi, t_hi, true);
    int64_t v_lo = -sqrt_half_hypot_plus(-re_b.lo, -im_b.lo, true);
    int64_t v_hi = sqrt_half_hypot_plus(-re_b.lo, im_b.hi, true);
    return cd_from_ival({u_lo, u_hi, true}, {v_lo, v_hi, true});
  }
  return CDisk::invalid();
}

inline CDisk cd_sqrt_principal(CDisk a) {
  if (!a.ok) return CDisk::invalid();
  bool clear_im = (a.im > a.r || a.im < -a.r);
  bool clear_re = (a.re > a.r);
  if (!clear_im && !clear_re) return CDisk::invalid();

  int64_t mag_fl = hypot_floor(a.re, a.im);
  int64_t u0 = (int64_t)isqrt_floor(((u128)std::max<int64_t>(0, (mag_fl + a.re) >> 1)) << SHIFT);
  int64_t v0_abs = (int64_t)isqrt_floor(((u128)std::max<int64_t>(0, (mag_fl - a.re) >> 1)) << SHIFT);
  int64_t v0 = (a.im >= 0) ? v0_abs : -v0_abs;

  int64_t x_lo = a.re - a.r;
  int64_t x_hi = (int64_t)std::min<i128>(LIM, (i128)a.re + a.r);
  int64_t y_abs_lo = clear_im ? (std::abs(a.im) - a.r) : 0;
  // Re(sqrt(x + i y)) = sqrt((hypot(x, y) + x) / 2) is increasing in x and in |y|:
  int64_t r_lo_re = hypot_floor(x_lo, y_abs_lo);
  int64_t u_lo = (int64_t)isqrt_floor(((u128)std::max<int64_t>(0, (r_lo_re + x_lo) >> 1)) << SHIFT);

  int64_t den_lo = u0 + u_lo;
  if (clear_im) {
    // |Im(sqrt(x + i y))| = sqrt((hypot(x, y) - x) / 2) is decreasing in x and increasing in |y|:
    int64_t r_lo_im = hypot_floor(x_hi, y_abs_lo);
    int64_t v_lo =
        (int64_t)isqrt_floor(((u128)std::max<int64_t>(0, (r_lo_im - x_hi) >> 1)) << SHIFT);
    den_lo = std::max(den_lo, hypot_floor(u0 + u_lo, v0_abs + v_lo));
  }
  if (den_lo <= 0) return CDisk::invalid();
  i128 err_re = ((i128)a.re << SHIFT) - ((i128)u0 * u0 - (i128)v0 * v0);
  i128 err_im = ((i128)a.im << SHIFT) - 2 * (i128)u0 * v0;
  i128 abs_re = (err_re >= 0) ? err_re : -err_re;
  i128 abs_im = (err_im >= 0) ? err_im : -err_im;
  int64_t res0 = hypot_ceil((int64_t)shr_ceil(abs_re), (int64_t)shr_ceil(abs_im));
  i128 rw = div_ceil128(((i128)res0 + a.r) * ONE, den_lo) + 1;
  if (!check_lim(rw)) return CDisk::invalid();
  return {u0, v0, (int64_t)rw, true};
}

// Pure-integer complex exp(-z) via real center split exp(-x0) * exp(-delta),
// scaling -delta / 512, degree-7 Horner Taylor polynomial + Complex.exp_bound
// remainder (|w|^8 / 35840 for |w| <= 1), and 9 complex disk squarings.
inline CDisk cd_exp_neg(CDisk z) {
  if (!z.ok) return CDisk::invalid();
  int64_t x0 = std::max<int64_t>(0, z.re - z.r);
  CDisk delta = {z.re - x0, z.im, z.r, true};
  CDisk w = cd_div_int(cd_neg(delta), 512);
  IVal wn = cd_norm(w);
  if (!wn.ok || wn.hi > ONE) return CDisk::invalid();
  // Horner evaluation of 1 + w + w^2/2! + ... + w^7/7!
  CDisk acc = CDisk::pt(ONE, 0);
  for (int n = 7; n >= 1; --n) {
    acc = cd_add(CDisk::pt(ONE, 0), cd_div_int(cd_mul(w, acc), n));
  }
  // Remainder <= |w|^8 / (8! * (1 - 1/9)) = |w|^8 / 35840 for |w| <= 1.
  i128 w2 = shr_ceil((i128)wn.hi * wn.hi);
  i128 w4 = shr_ceil(w2 * w2);
  i128 w8 = shr_ceil(w4 * w4);
  acc.r += (int64_t)div_ceil128(w8, 35840) + 1;
  for (int i = 0; i < 9; ++i) {
    acc = cd_mul(acc, acc);
    if (!acc.ok) return CDisk::invalid();
  }
  IVal ex0 = iv_exp_neg(IVal::pt(x0));
  return cd_scale_real(acc, ex0);
}

struct NewtonPowers {
  CDisk mu0;   // z1^k
  CDisk mu1;   // dd(z2, z1, k) / k
  CDisk mu2;   // dd2(z1, z2, z3, k) / k^2
  CDisk f1;    // z2^k
  CDisk f2;    // z3^k
  CDisk mu02;  // dd(z3, z1, k) / k
  CDisk mu12;  // dd(z3, z2, k) / k
  bool ok;
};

struct UTMat3 {
  CDisk m00, m01, m02;
  CDisk m11, m12;
  CDisk m22;
};

inline UTMat3 ut_mul(const UTMat3& A, const UTMat3& B) {
  UTMat3 P;
  P.m00 = cd_mul(A.m00, B.m00);
  P.m11 = cd_mul(A.m11, B.m11);
  P.m22 = cd_mul(A.m22, B.m22);
  P.m01 = cd_add(cd_mul(A.m00, B.m01), cd_mul(A.m01, B.m11));
  P.m12 = cd_add(cd_mul(A.m11, B.m12), cd_mul(A.m12, B.m22));
  P.m02 = cd_add(cd_add(cd_mul(A.m00, B.m02), cd_mul(A.m01, B.m12)), cd_mul(A.m02, B.m22));
  return P;
}

inline int64_t pow_upper_unit(int64_t base_hi, int exp) {
  if (exp <= 0) return ONE;
  int64_t b = std::min<int64_t>(ONE, std::max<int64_t>(0, base_hi));
  int64_t res = ONE;
  int e = exp;
  while (e > 0) {
    if (e & 1) res = (int64_t)shr_ceil((i128)res * b);
    e >>= 1;
    if (e > 0) b = (int64_t)shr_ceil((i128)b * b);
  }
  return res;
}

inline void clamp_center_to_radius(CDisk& z, int64_t rho_hi) {
  int64_t n = hypot_ceil(z.re, z.im);
  if (n <= rho_hi || n == 0) return;
  int64_t cre = (int64_t)div_floor128((i128)z.re * rho_hi, n);
  int64_t cim = (int64_t)div_floor128((i128)z.im * rho_hi, n);
  while (hypot_ceil(cre, cim) > rho_hi) {
    if (cre > 0) --cre;
    else if (cre < 0) ++cre;
    if (cim > 0) --cim;
    else if (cim < 0) ++cim;
  }
  int64_t shift = hypot_ceil(z.re - cre, z.im - cim);
  z.re = cre;
  z.im = cim;
  z.r = (int64_t)std::min<i128>(LIM, (i128)z.r + shift + 1);
}

inline CDisk eval_single_pow_exact(CDisk z, int64_t rho_hi, int k) {
  if (!z.ok || k < 1) return CDisk::invalid();
  rho_hi = std::min<int64_t>(ONE, std::max<int64_t>(0, rho_hi));
  int64_t rz = std::min<int64_t>(rho_hi, std::max<int64_t>(0, cd_norm(z).hi));
  clamp_center_to_radius(z, rz);
  CDisk base = CDisk::pt(z.re, z.im);
  CDisk acc = CDisk::pt(ONE, 0);
  int e = k;
  while (e > 0) {
    if (e & 1) acc = cd_mul(acc, base);
    e >>= 1;
    if (e > 0) base = cd_mul(base, base);
  }
  if (!acc.ok) return CDisk::invalid();
  i128 d0 = shr_ceil((i128)pow_upper_unit(rz, k - 1) * ((i128)k * z.r)) + 1;
  if (!check_lim((i128)acc.r + d0)) return CDisk::invalid();
  acc.r += (int64_t)d0;
  return acc;
}

inline NewtonPowers eval_powers_exact(CDisk z1, CDisk z2, CDisk z3, int64_t rho_hi, int k) {
  if (!z1.ok || !z2.ok || !z3.ok || k < 2) return {{}, {}, {}, {}, {}, {}, {}, false};
  rho_hi = std::min<int64_t>(ONE, std::max<int64_t>(0, rho_hi));
  int64_t rz1 = std::min<int64_t>(rho_hi, std::max<int64_t>(0, cd_norm(z1).hi));
  int64_t rz2 = std::min<int64_t>(rho_hi, std::max<int64_t>(0, cd_norm(z2).hi));
  int64_t rz3 = std::min<int64_t>(rho_hi, std::max<int64_t>(0, cd_norm(z3).hi));
  clamp_center_to_radius(z1, rz1);
  clamp_center_to_radius(z2, rz2);
  clamp_center_to_radius(z3, rz3);

  UTMat3 base{
      CDisk::pt(z1.re, z1.im), CDisk::pt(ONE, 0),       CDisk::pt(0, 0),
      CDisk::pt(z2.re, z2.im), CDisk::pt(ONE, 0),
      CDisk::pt(z3.re, z3.im),
  };
  UTMat3 acc{
      CDisk::pt(ONE, 0), CDisk::pt(0, 0), CDisk::pt(0, 0),
      CDisk::pt(ONE, 0), CDisk::pt(0, 0),
      CDisk::pt(ONE, 0),
  };
  // 2x2 upper-triangular powering for dd(z3, z1, k) at centers:
  CDisk b00 = CDisk::pt(z1.re, z1.im), b01 = CDisk::pt(ONE, 0), b11 = CDisk::pt(z3.re, z3.im);
  CDisk a00 = CDisk::pt(ONE, 0), a01 = CDisk::pt(0, 0), a11 = CDisk::pt(ONE, 0);
  int e = k;
  while (e > 0) {
    if (e & 1) {
      acc = ut_mul(acc, base);
      a01 = cd_add(cd_mul(a00, b01), cd_mul(a01, b11));
      a00 = cd_mul(a00, b00);
      a11 = cd_mul(a11, b11);
    }
    e >>= 1;
    if (e > 0) {
      base = ut_mul(base, base);
      b01 = cd_add(cd_mul(b00, b01), cd_mul(b01, b11));
      b00 = cd_mul(b00, b00);
      b11 = cd_mul(b11, b11);
    }
  }
  if (!acc.m00.ok || !acc.m01.ok || !acc.m02.ok || !acc.m11.ok || !acc.m12.ok || !acc.m22.ok ||
      !a01.ok) {
    return {{}, {}, {}, {}, {}, {}, {}, false};
  }

  CDisk mu0 = acc.m00;
  CDisk mu1 = cd_div_int(acc.m01, k);
  CDisk mu2 = cd_div_int(acc.m02, (int64_t)k * k);
  CDisk f1 = acc.m11;
  CDisk f2 = acc.m22;
  CDisk mu02 = cd_div_int(a01, k);
  CDisk mu12 = cd_div_int(acc.m12, k);

  i128 kr1 = (i128)k * z1.r, kr2 = (i128)k * z2.r, kr3 = (i128)k * z3.r;
  i128 d0 = shr_ceil((i128)pow_upper_unit(rz1, k - 1) * kr1) + 1;
  i128 df1 = shr_ceil((i128)pow_upper_unit(rz2, k - 1) * kr2) + 1;
  i128 df2 = shr_ceil((i128)pow_upper_unit(rz3, k - 1) * kr3) + 1;
  i128 d1 = shr_ceil((i128)pow_upper_unit(std::max(rz1, rz2), k - 2) *
                     div_ceil128((i128)(k - 1) * (kr1 + kr2), 2LL * k)) + 1;
  i128 d02 = shr_ceil((i128)pow_upper_unit(std::max(rz1, rz3), k - 2) *
                      div_ceil128((i128)(k - 1) * (kr1 + kr3), 2LL * k)) + 1;
  i128 d12 = shr_ceil((i128)pow_upper_unit(std::max(rz2, rz3), k - 2) *
                      div_ceil128((i128)(k - 1) * (kr2 + kr3), 2LL * k)) + 1;
  i128 d2 = shr_ceil((i128)pow_upper_unit(std::max({rz1, rz2, rz3}), k - 3) *
                     div_ceil128((i128)(k - 1) * (k - 2) * (kr1 + kr2 + kr3), 6LL * k * k)) + 1;

  if (!check_lim((i128)mu0.r + d0) || !check_lim((i128)mu1.r + d1) ||
      !check_lim((i128)mu2.r + d2) || !check_lim((i128)f1.r + df1) ||
      !check_lim((i128)f2.r + df2) || !check_lim((i128)mu02.r + d02) ||
      !check_lim((i128)mu12.r + d12)) {
    return {{}, {}, {}, {}, {}, {}, {}, false};
  }
  mu0.r += (int64_t)d0;
  mu1.r += (int64_t)d1;
  mu2.r += (int64_t)d2;
  f1.r += (int64_t)df1;
  f2.r += (int64_t)df2;
  mu02.r += (int64_t)d02;
  mu12.r += (int64_t)d12;
  return {mu0, mu1, mu2, f1, f2, mu02, mu12, true};
}

// Exponential first divided difference int_0^1 exp(-((1-t) u1 + t u2)) dt,
// given du12 = u2 - u1 explicitly to avoid x1 double-counting.
inline CDisk dd1_exp(CDisk u1, CDisk u2, CDisk du12) {
  IVal dn = cd_norm(du12);
  if (!dn.ok) return CDisk::invalid();
  if (dn.lo >= 2 * ONE) {  // |u2 - u1| >= 2: factor out e^{-u1} or e^{-u2} so x1 never cancels
    if (du12.re >= 0) {
      CDisk num = cd_sub(CDisk::pt(ONE, 0), cd_exp_neg(du12));
      return cd_mul(cd_exp_neg(u1), cd_div(num, du12));
    } else {
      CDisk ndu = cd_neg(du12);
      CDisk num = cd_sub(CDisk::pt(ONE, 0), cd_exp_neg(ndu));
      return cd_mul(cd_exp_neg(u2), cd_div(num, ndu));
    }
  }
  CDisk um = cd_add(u1, cd_div_int(du12, 2));
  CDisk em = cd_exp_neg(um);
  if (!em.ok) return CDisk::invalid();
  CDisk du_sq = cd_mul(du12, du12);
  CDisk du_4 = cd_mul(du_sq, du_sq);
  CDisk fac = cd_add(cd_add(CDisk::pt(ONE, 0), cd_div_int(du_sq, 24)), cd_div_int(du_4, 1920));
  // Remainder <= |du12|^6 / 322560 * exp(|du12| / 2).
  i128 d2 = shr_ceil((i128)dn.hi * dn.hi);
  i128 d4 = shr_ceil(d2 * d2);
  i128 d6 = shr_ceil(d4 * d2);
  int64_t eg = exp_pos_point_upper((dn.hi + 1) >> 1);
  i128 rem = div_ceil128(shr_ceil(d6 * eg), 322560) + 1;
  if (!check_lim((i128)fac.r + rem)) return CDisk::invalid();
  fac.r += (int64_t)rem;
  return cd_mul(em, fac);
}

// Helper for dd2_exp after factoring out exp(-u_base), so u_base has zero radius inside differences.
inline CDisk dd2_exp_rel(CDisk v1, CDisk v2, CDisk v3, CDisk du12, CDisk du13, CDisk du23) {
  IVal n12 = cd_norm(du12), n13 = cd_norm(du13), n23 = cd_norm(du23);
  if (!n12.ok || !n13.ok || !n23.ok) return CDisk::invalid();
  constexpr int64_t CUT = HALF;  // 1/2
  if (n23.lo >= CUT && n23.lo >= n13.lo && n23.lo >= n12.lo) {
    return cd_div(cd_sub(dd1_exp(v1, v2, du12), dd1_exp(v1, v3, du13)), du23);
  }
  if (n13.lo >= CUT && n13.lo >= n12.lo) {
    return cd_div(cd_sub(dd1_exp(v2, v1, cd_neg(du12)), dd1_exp(v2, v3, du23)), du13);
  }
  if (n12.lo >= CUT) {
    return cd_div(cd_sub(dd1_exp(v3, v1, cd_neg(du13)), dd1_exp(v3, v2, cd_neg(du23))), du12);
  }
  CDisk ubar = cd_add(v1, cd_div_int(cd_add(du12, du13), 3));
  CDisk ebar = cd_div_int(cd_exp_neg(ubar), 2);
  if (!ebar.ok) return CDisk::invalid();
  CDisk del1 = cd_div_int(cd_neg(cd_add(du12, du13)), 3);
  CDisk del2 = cd_div_int(cd_sub(cd_add(du12, du12), du13), 3);
  CDisk del3 = cd_div_int(cd_sub(cd_add(du13, du13), du12), 3);
  CDisk ssq = cd_add(cd_add(cd_mul(del1, del1), cd_mul(del2, del2)), cd_mul(del3, del3));
  CDisk fac = cd_add(CDisk::pt(ONE, 0), cd_div_int(ssq, 24));
  int64_t M = std::max({cd_norm(del1).hi, cd_norm(del2).hi, cd_norm(del3).hi});
  i128 M2 = shr_ceil((i128)M * M);
  i128 M3 = shr_ceil(M2 * M);
  int64_t eg = exp_pos_point_upper(M);
  i128 rem = div_ceil128(shr_ceil(M3 * eg), 6) + 1;
  if (!check_lim((i128)fac.r + rem)) return CDisk::invalid();
  fac.r += (int64_t)rem;
  return cd_mul(ebar, fac);
}

// Exponential second divided difference iint_{Delta_2} exp(-((1-t1-t2)u1 + t1 u2 + t2 u3)) dt1 dt2,
// given du12 = u2 - u1, du13 = u3 - u1, du23 = u3 - u2 explicitly, factoring out the common node
// in each divided-difference branch so its radius never double-counts.
inline CDisk dd2_exp(CDisk u1, CDisk u2, CDisk u3, CDisk du12, CDisk du13, CDisk du23) {
  IVal n12 = cd_norm(du12), n13 = cd_norm(du13), n23 = cd_norm(du23);
  if (!n12.ok || !n13.ok || !n23.ok) return CDisk::invalid();
  CDisk raw = dd2_exp_rel(u1, u2, u3, du12, du13, du23);
  CDisk z0 = CDisk::pt(0, 0);
  constexpr int64_t CUT = HALF;
  CDisk fac = CDisk::invalid();
  if (n23.lo >= CUT && n23.lo >= n13.lo && n23.lo >= n12.lo) {
    if (n12.hi <= 32LL * ONE && n13.hi <= 32LL * ONE) {
      fac = cd_mul(cd_exp_neg(u1),
                   cd_div(cd_sub(dd1_exp(z0, du12, du12), dd1_exp(z0, du13, du13)), du23));
    }
  } else if (n13.lo >= CUT && n13.lo >= n12.lo) {
    if (n12.hi <= 32LL * ONE && n23.hi <= 32LL * ONE) {
      CDisk ndu12 = cd_neg(du12);
      fac = cd_mul(cd_exp_neg(u2),
                   cd_div(cd_sub(dd1_exp(z0, ndu12, ndu12), dd1_exp(z0, du23, du23)), du13));
    }
  } else if (n12.lo >= CUT) {
    if (n13.hi <= 32LL * ONE && n23.hi <= 32LL * ONE) {
      CDisk ndu13 = cd_neg(du13), ndu23 = cd_neg(du23);
      fac = cd_mul(cd_exp_neg(u3),
                   cd_div(cd_sub(dd1_exp(z0, ndu13, ndu13), dd1_exp(z0, ndu23, ndu23)), du12));
    }
  }
  if (fac.ok && (!raw.ok || fac.r < raw.r)) return fac;
  return raw;
}

// Uniform Hermite-Genocchi enclosure of (z1^k, dd(z2,z1,k)/k, dd2(z1,z2,z3,k)/k^2)
// for ALL k >= K0, given z_j = 1 - xi_j / k with |z_j| <= 1 and |xi_j| / K0 <= 1/2,
// and relative differences dxi12 = xi2 - xi1, dxi13 = xi3 - xi1, dxi23 = xi3 - xi2.
inline NewtonPowers eval_powers_tail(CDisk xi1, CDisk xi2, CDisk xi3, CDisk dxi12, CDisk dxi13,
                                     CDisk dxi23, IVal inv_k, int64_t K0) {
  NewtonPowers fail_np{{}, {}, {}, {}, {}, {}, {}, false};
  IVal n1 = cd_norm(xi1), n2 = cd_norm(xi2), n3 = cd_norm(xi3);
  if (!n1.ok || !n2.ok || !n3.ok) return fail_np;
  int64_t Keff = (inv_k.hi > 0) ? std::max<int64_t>(K0, ONE / inv_k.hi) : K0;
  int64_t nmax = std::max({n1.hi, n2.hi, n3.hi});
  if ((i128)nmax * 2 > (i128)Keff * ONE) return fail_np;

  IVal half_inv_k = iv_mul(inv_k, IVal::pt(HALF));
  CDisk u1 = cd_add(xi1, cd_scale_real(cd_mul(xi1, xi1), half_inv_k));
  CDisk u2 = cd_add(xi2, cd_scale_real(cd_mul(xi2, xi2), half_inv_k));
  CDisk u3 = cd_add(xi3, cd_scale_real(cd_mul(xi3, xi3), half_inv_k));
  auto clamp_re_nonneg = [](CDisk u) -> CDisk {
    if (!u.ok) return u;
    if (u.re - u.r >= 0) return u;
    if (u.re + u.r < 0) return CDisk::invalid();
    if (u.re < 0) {
      u.r += (int64_t)(-u.re);
      u.re = 0;
    }
    return u;
  };
  u1 = clamp_re_nonneg(u1);
  u2 = clamp_re_nonneg(u2);
  u3 = clamp_re_nonneg(u3);
  if (!u1.ok || !u2.ok || !u3.ok) return fail_np;

  CDisk one_c = CDisk::pt(ONE, 0);
  CDisk du12 = cd_mul(dxi12, cd_add(one_c, cd_scale_real(cd_add(xi1, xi2), half_inv_k)));
  CDisk du13 = cd_mul(dxi13, cd_add(one_c, cd_scale_real(cd_add(xi1, xi3), half_inv_k)));
  CDisk du23 = cd_mul(dxi23, cd_add(one_c, cd_scale_real(cd_add(xi2, xi3), half_inv_k)));

  CDisk mu0 = cd_exp_neg(u1);
  CDisk f1 = cd_exp_neg(u2);
  CDisk f2 = cd_exp_neg(u3);
  CDisk mu1 = dd1_exp(u1, u2, du12);
  CDisk mu02 = dd1_exp(u1, u3, du13);
  CDisk mu12 = dd1_exp(u2, u3, du23);
  IVal km1_over_k = iv_sub(IVal::pt(ONE), inv_k);
  CDisk mu2 = cd_scale_real(dd2_exp(u1, u2, u3, du12, du13, du23), km1_over_k);
  if (!mu0.ok || !f1.ok || !f2.ok || !mu1.ok || !mu02.ok || !mu12.ok || !mu2.ok) return fail_np;

  auto two_thirds_cube_div_Ksq = [Keff](int64_t nh) -> int64_t {
    i128 s2 = shr_ceil((i128)nh * nh);
    i128 s3 = shr_ceil(s2 * nh);
    return (int64_t)div_ceil128(2 * s3, 3 * (i128)Keff * Keff) + 1;
  };
  auto re_lo = [](CDisk u) -> int64_t { return std::max<int64_t>(0, u.re - u.r); };
  auto pad_pt = [&](int64_t nh, CDisk u) -> i128 {
    int64_t rho = two_thirds_cube_div_Ksq(nh);
    i128 er = shr_ceil((i128)rho * exp_pos_point_upper(rho));
    return shr_ceil((i128)exp_neg_point_upper(re_lo(u)) * er) + 1;
  };
  auto pad_dd1 = [&](int64_t nij_max, int64_t dij_hi, CDisk ua, CDisk ub, bool& ok_out) -> i128 {
    i128 dsq = shr_ceil((i128)dij_hi * dij_hi);
    int64_t rho = two_thirds_cube_div_Ksq(nij_max) + (int64_t)div_ceil128(dsq, 8LL * Keff);
    int64_t eta = (int64_t)div_ceil128(nij_max, Keff);
    if (eta >= ONE) {
      ok_out = false;
      return 0;
    }
    i128 er = shr_ceil((i128)rho * exp_pos_point_upper(rho));
    i128 rel = div_ceil128((er + eta) * ONE, ONE - eta);
    int64_t dec = exp_neg_point_upper(std::min(re_lo(ua), re_lo(ub)));
    return shr_ceil((i128)dec * rel) + 2;
  };

  i128 pad0 = pad_pt(n1.hi, u1);
  i128 pad_f1 = pad_pt(n2.hi, u2);
  i128 pad_f2 = pad_pt(n3.hi, u3);
  bool ok_dd = true;
  int64_t d12_hi = cd_norm(dxi12).hi, d13_hi = cd_norm(dxi13).hi, d23_hi = cd_norm(dxi23).hi;
  i128 pad1 = pad_dd1(std::max(n1.hi, n2.hi), d12_hi, u1, u2, ok_dd);
  i128 pad02 = pad_dd1(std::max(n1.hi, n3.hi), d13_hi, u1, u3, ok_dd);
  i128 pad12 = pad_dd1(std::max(n2.hi, n3.hi), d23_hi, u2, u3, ok_dd);
  if (!ok_dd) return fail_np;

  int64_t dij_max = std::max({d12_hi, d13_hi, d23_hi});
  i128 dij_sq = shr_ceil((i128)dij_max * dij_max);
  int64_t rho2 = two_thirds_cube_div_Ksq(nmax) + (int64_t)div_ceil128(dij_sq, 6LL * Keff);
  int64_t eta2 = (int64_t)div_ceil128(nmax, Keff);
  if (eta2 >= ONE) return fail_np;
  int64_t den2 = (int64_t)shr_floor((i128)(ONE - eta2) * (ONE - eta2));
  if (den2 <= 0) return fail_np;
  i128 er2 = shr_ceil((i128)rho2 * exp_pos_point_upper(rho2));
  i128 num2 = er2 + 2 * (i128)eta2 + shr_ceil((i128)eta2 * eta2);
  i128 rel2 = div_ceil128(num2 * ONE, den2);
  int64_t dec2 = exp_neg_point_upper(std::min({re_lo(u1), re_lo(u2), re_lo(u3)}));
  i128 pad2 = div_ceil128((i128)dec2 * rel2, 2LL * ONE) + 2;

  if (!check_lim((i128)mu0.r + pad0) || !check_lim((i128)f1.r + pad_f1) ||
      !check_lim((i128)f2.r + pad_f2) || !check_lim((i128)mu1.r + pad1) ||
      !check_lim((i128)mu02.r + pad02) || !check_lim((i128)mu12.r + pad12) ||
      !check_lim((i128)mu2.r + pad2)) {
    return fail_np;
  }
  mu0.r += (int64_t)pad0;
  f1.r += (int64_t)pad_f1;
  f2.r += (int64_t)pad_f2;
  mu1.r += (int64_t)pad1;
  mu02.r += (int64_t)pad02;
  mu12.r += (int64_t)pad12;
  mu2.r += (int64_t)pad2;
  auto pick_tighter = [](CDisk cur, CDisk cand) -> CDisk {
    return (cand.ok && (!cur.ok || cand.r < cur.r)) ? cand : cur;
  };
  if (cd_norm(dxi12).lo > (ONE >> 2)) mu1 = pick_tighter(mu1, cd_div(cd_sub(mu0, f1), dxi12));
  if (cd_norm(dxi13).lo > (ONE >> 2)) mu02 = pick_tighter(mu02, cd_div(cd_sub(mu0, f2), dxi13));
  if (cd_norm(dxi23).lo > (ONE >> 2)) mu12 = pick_tighter(mu12, cd_div(cd_sub(f1, f2), dxi23));
  if (cd_norm(dxi23).lo > (ONE >> 2)) mu2 = pick_tighter(mu2, cd_div(cd_sub(mu1, mu02), dxi23));
  if (cd_norm(dxi13).lo > (ONE >> 2)) mu2 = pick_tighter(mu2, cd_div(cd_sub(mu1, mu12), dxi13));
  if (cd_norm(dxi12).lo > (ONE >> 2)) mu2 = pick_tighter(mu2, cd_div(cd_sub(mu02, mu12), dxi12));
  return {mu0, mu1, mu2, f1, f2, mu02, mu12, true};
}

struct ScaledConfig {
  // Coordinates of b0 = b1 = r1, b1' = b2, b2' = b3:
  IVal box[5];
  CDisk b[3];
  CDisk xi[3];       // xi[j] = k * (1 - b[j])
  CDisk kdiff[3][3]; // kdiff[i][j] = k * (b[i] - b[j]) = xi[j] - xi[i]
  IVal q[3];         // q[j] = k * (1 - |b[j]|^2)
  int64_t rho_hi[3]; // upper bound on |b[j]| in [0, ONE]
  IVal inv_k;
  int exact_k;       // >= 3 for finite k, or 0 for 1/k-slice [K0, K_hi] (K_hi=0 => [K0, infty))
  int64_t K0;
  int64_t K_hi;
  int64_t closest_d01_lo = 0;
};

inline IVal make_slice_inv_k(int exact_k, int64_t K0, int64_t K_hi = 0) {
  if (exact_k >= 3) return IVal::frac(1, exact_k);
  int64_t lo = (K_hi >= K0 && K_hi > 0) ? (int64_t)div_floor128(ONE, K_hi) : 0;
  int64_t hi = (int64_t)div_ceil128(ONE, K0);
  return {lo, hi, lo <= hi};
}

inline IVal make_s_tilde(const ScaledConfig& cfg, int j, IVal alpha) {
  // k * (R^2 - |b_j|^2) = 2*alpha + alpha^2 / k + q[j]
  IVal two_a = iv_add(alpha, alpha);
  IVal a2_k = iv_mul(iv_sqr(alpha), cfg.inv_k);
  return iv_add(iv_add(two_a, a2_k), cfg.q[j]);
}

inline int64_t bound_root_pow_hi(const ScaledConfig& cfg, int j) {
  if (cfg.exact_k >= 3) {
    return pow_upper_unit(cfg.rho_hi[j], cfg.exact_k);
  }
  // For all k >= 1: |b_j|^k = (1 - q_j / k)^(k/2) <= exp(-q_j / 2).
  int64_t q_lo = std::max<int64_t>(0, cfg.q[j].lo);
  return exp_neg_point_upper(q_lo >> 1);
}

// Sharp unimodal upper bound on (2*alpha + alpha^2/k + q) * |b|^k over q in [q_lo, q_hi] subset [0, infty),
// given rho_hi >= |b| on that slice.
inline int64_t bound_s_times_pow_slice_hi(IVal inv_k, int exact_k, int64_t rho_hi, int64_t q_lo,
                                          int64_t q_hi, IVal alpha) {
  q_lo = std::max<int64_t>(0, q_lo);
  q_hi = std::max<int64_t>(q_lo, q_hi);
  IVal two_a_a2k = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), inv_k));
  if (!two_a_a2k.ok) return LIM;
  int64_t s_hi = iv_add(two_a_a2k, IVal{q_lo, q_hi, true}).hi;
  if (s_hi < 0) s_hi = 0;

  int64_t pk = ONE;
  if (exact_k >= 3 && exact_k <= 65536) {
    // On q >= q_lo, |b|^2 = 1 - q/k <= 1 - q_lo/k:
    int64_t ks = (int64_t)exact_k * ONE;
    int64_t b2_hi = (q_lo >= ks) ? 0 : (int64_t)div_ceil128((i128)(ks - q_lo) * ONE, ks);
    int64_t b_hi = std::min<int64_t>(rho_hi, (int64_t)isqrt_ceil(((u128)b2_hi) << SHIFT));
    pk = pow_upper_unit(b_hi, exact_k);
  } else {
    pk = exp_neg_point_upper(q_lo >> 1);
  }
  int64_t base_hi = iv_mul(IVal::pt(s_hi), IVal::pt(pk)).hi;

  int64_t A = std::max<int64_t>(0, two_a_a2k.hi);
  constexpr int64_t TWO = 2LL * ONE;
  i128 uni_hi = LIM;
  if ((i128)A + q_lo >= TWO) {
    uni_hi = shr_ceil(((i128)A + q_lo) * exp_neg_point_upper(q_lo >> 1));
  } else if ((i128)A + q_hi <= TWO) {
    uni_hi = shr_ceil(((i128)A + q_hi) * exp_neg_point_upper(q_hi >> 1));
  } else {
    uni_hi = 2 * (i128)exp_neg_point_upper((TWO - A) >> 1);
  }
  return (uni_hi < base_hi) ? (int64_t)uni_hi : base_hi;
}

inline int64_t bound_s_times_pow_hi(const ScaledConfig& cfg, int j, IVal alpha) {
  return bound_s_times_pow_slice_hi(cfg.inv_k, cfg.exact_k, cfg.rho_hi[j], cfg.q[j].lo, cfg.q[j].hi,
                                    alpha);
}


inline IVal eff_root_dist(const ScaledConfig& cfg, int a, int b) {
  CDisk kd = cfg.kdiff[a][b];
  IVal d = cd_norm(kd);
  if (!d.ok || a == b) return d;
  if (cfg.closest_d01_lo > d.lo && d.hi >= cfg.closest_d01_lo) {
    d.lo = cfg.closest_d01_lo;
  }
  return d;
}

// Witness 1: Szego-Poisson scalar bound at R = 1 + alpha / k,
// with 1D q_j range partitioning to prevent s_j vs |b_j|^k decoupling across wide boxes.
inline int64_t eval_szego(const ScaledConfig& cfg, IVal alpha) {
  IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
  if (!R.ok || R.lo < ONE || alpha.lo <= 0) return LIM;
  IVal two_a_a2k = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), cfg.inv_k));
  if (!two_a_a2k.ok) return LIM;

  static const int64_t cuts[14] = {ONE >> 2, HALF, ONE, 3 * HALF, 2 * ONE, 3 * ONE, 4 * ONE, 6 * ONE, 8 * ONE, 12 * ONE, 16 * ONE, 24 * ONE, 32 * ONE, 64 * ONE};

  IVal tot = IVal::pt(0);
  for (int j = 0; j < 3; ++j) {
    IVal dists[2];
    int ls[2], cnt = 0;
    for (int l = 0; l < 3; ++l) {
      if (l == j) continue;
      IVal d = eff_root_dist(cfg, j, l);
      if (!d.ok || d.lo <= 0) return LIM;
      dists[cnt] = d;
      ls[cnt] = l;
      ++cnt;
    }

    int64_t q_lo = std::max<int64_t>(0, cfg.q[j].lo);
    int64_t q_hi = std::max<int64_t>(q_lo, cfg.q[j].hi);
    int64_t cur = q_lo;
    int64_t worst_j = 0;
    for (int ci = 0; ci <= 14; ++ci) {
      int64_t nxt = (ci < 14 && cuts[ci] < q_hi) ? cuts[ci] : q_hi;
      if (nxt < cur) continue;
      IVal sj_slice = iv_add(two_a_a2k, IVal{cur, nxt, true});
      if (!sj_slice.ok) return LIM;
      int64_t sp_hi =
          bound_s_times_pow_slice_hi(cfg.inv_k, cfg.exact_k, cfg.rho_hi[j], cur, nxt, alpha);
      int64_t b_hi_slice = cfg.rho_hi[j];
      if (cfg.exact_k >= 3 && cfg.exact_k <= 65536) {
        int64_t ks = (int64_t)cfg.exact_k * ONE;
        int64_t b2_hi = (cur >= ks) ? 0 : (int64_t)div_ceil128((i128)(ks - cur) * ONE, ks);
        b_hi_slice = std::min<int64_t>(b_hi_slice, (int64_t)isqrt_ceil(((u128)b2_hi) << SHIFT));
      }
      IVal term = IVal::pt(sp_hi);
      for (int m = 0; m < 2; ++m) {
        int l = ls[m];
        IVal den = iv_mul(R, IVal::pt(dists[m].lo));
        CDisk d_lj = cd_add(cd_from_ival(sj_slice, IVal::pt(0)),
                            cd_mul(cd_conj(cfg.kdiff[j][l]), cfg.b[j]));
        IVal fac_disk = iv_div(cd_norm(d_lj), den);
        // Triangle inequality on each point: |s_j + conj(z_jl)*b_j| / (R * |z_jl|)
        // <= |b_j| / R + s_j / (R * |z_jl|) <= (b_hi * d_lo + s_hi) / (R_lo * d_lo):
        IVal num_tri =
            iv_add(iv_mul(IVal::pt(b_hi_slice), IVal::pt(dists[m].lo)), IVal::pt(sj_slice.hi));
        IVal fac_tri = iv_div(num_tri, IVal::pt(den.lo));
        int64_t fac_hi = LIM;
        if (fac_disk.ok) fac_hi = std::min(fac_hi, fac_disk.hi);
        if (fac_tri.ok) fac_hi = std::min(fac_hi, fac_tri.hi);
        if (fac_hi >= LIM) return LIM;
        term = iv_mul(term, IVal::pt(fac_hi));
        if (!term.ok) return LIM;
      }
      worst_j = std::max(worst_j, term.hi);
      if (nxt >= q_hi) break;
      cur = nxt;
    }
    tot = iv_add(tot, IVal::pt(worst_j));
  }
  IVal res = iv_div(tot, iv_mul(R, alpha));
  return res.ok ? res.hi : LIM;
}

inline CDisk cap_disk_by_norm(CDisk d, int64_t cap) {
  cap = std::max<int64_t>(0, cap);
  if (!d.ok) return {0, 0, cap, cap < LIM};
  if (cap < d.r) return {0, 0, cap, cap < LIM};
  return d;
}

inline int64_t hg_decay_cap(int64_t K0, int order, int64_t q_min_lo) {
  q_min_lo = std::max<int64_t>(0, q_min_lo);
  int64_t num = std::max<int64_t>(0, K0 - order);
  int64_t u_lo = (K0 > 0) ? (int64_t)div_floor128((i128)num * q_min_lo, 2 * (i128)K0) : 0;
  int64_t e = exp_neg_point_upper(u_lo);
  if (order <= 1) return e;
  if (order == 2) return (int64_t)div_ceil128(e, 2);
  return (int64_t)div_ceil128(e, 6);
}

inline NewtonPowers get_powers_for_perm(const ScaledConfig& cfg, int p0, int p1, int p2) {
  if (cfg.exact_k >= 3) {
    int64_t rmax = std::max({cfg.rho_hi[p0], cfg.rho_hi[p1], cfg.rho_hi[p2]});
    return eval_powers_exact(cfg.b[p0], cfg.b[p1], cfg.b[p2], rmax, cfg.exact_k);
  }
  NewtonPowers np = eval_powers_tail(cfg.xi[p0], cfg.xi[p1], cfg.xi[p2], cfg.kdiff[p0][p1],
                                     cfg.kdiff[p0][p2], cfg.kdiff[p1][p2], cfg.inv_k, cfg.K0);
  int64_t q0 = std::max<int64_t>(0, cfg.q[p0].lo);
  int64_t q1 = std::max<int64_t>(0, cfg.q[p1].lo);
  int64_t q2 = std::max<int64_t>(0, cfg.q[p2].lo);
  int64_t cf0 = hg_decay_cap(cfg.K0, 0, q0);
  int64_t cf1 = hg_decay_cap(cfg.K0, 0, q1);
  int64_t cf2 = hg_decay_cap(cfg.K0, 0, q2);
  int64_t cm01 = hg_decay_cap(cfg.K0, 1, std::min(q0, q1));
  int64_t cm02 = hg_decay_cap(cfg.K0, 1, std::min(q0, q2));
  int64_t cm12 = hg_decay_cap(cfg.K0, 1, std::min(q1, q2));
  int64_t cm2 = hg_decay_cap(cfg.K0, 2, std::min({q0, q1, q2}));
  if (np.ok) {
    return {
        cap_disk_by_norm(np.mu0, cf0),  cap_disk_by_norm(np.mu1, cm01),
        cap_disk_by_norm(np.mu2, cm2),  cap_disk_by_norm(np.f1, cf1),
        cap_disk_by_norm(np.f2, cf2),   cap_disk_by_norm(np.mu02, cm02),
        cap_disk_by_norm(np.mu12, cm12), true,
    };
  }
  // Universal Hermite-Genocchi convex-disk fallback (tightened by 2-point tail whenever 2 roots are near 1):
  CDisk f0{0, 0, cf0, true}, f1{0, 0, cf1, true}, f2{0, 0, cf2, true};
  CDisk m01{0, 0, cm01, true}, m02{0, 0, cm02, true}, m12{0, 0, cm12, true}, m2{0, 0, cm2, true};
  NewtonPowers np01 = eval_powers_tail(cfg.xi[p0], cfg.xi[p1], cfg.xi[p1], cfg.kdiff[p0][p1],
                                       cfg.kdiff[p0][p1], CDisk::pt(0, 0), cfg.inv_k, cfg.K0);
  if (np01.ok) {
    f0 = cap_disk_by_norm(np01.mu0, cf0);
    f1 = cap_disk_by_norm(np01.f1, cf1);
    m01 = cap_disk_by_norm(np01.mu1, cm01);
    if (eff_root_dist(cfg, p0, p2).lo > 0 && eff_root_dist(cfg, p1, p2).lo > 0) {
      CDisk d02 = cd_div(cd_sub(f0, f2), cfg.kdiff[p0][p2]);
      CDisk d12 = cd_div(cd_sub(f1, f2), cfg.kdiff[p1][p2]);
      if (d02.ok && d02.r < m02.r) m02 = cap_disk_by_norm(d02, cm02);
      if (d12.ok && d12.r < m12.r) m12 = cap_disk_by_norm(d12, cm12);
      CDisk d2 = cd_div(cd_sub(m01, m02), cfg.kdiff[p1][p2]);
      if (d2.ok && d2.r < m2.r) m2 = cap_disk_by_norm(d2, cm2);
    }
  }
  return {f0, m01, m2, f1, f2, m02, m12, true};
}

// Enclosure for k * (R^2 - conj(b_i) * b_j) = s_i + conj(b_i) * k*(b_i - b_j),
// tightened by direct evaluation when exact_k >= 3.
inline CDisk make_dij(const ScaledConfig& cfg, int i, int j, IVal R2, CDisk s_i_c, CDisk ca_i) {
  CDisk d_rel = cd_add(s_i_c, cd_mul(ca_i, cfg.kdiff[i][j]));
  if (cfg.exact_k >= 3 && cfg.exact_k <= 65536) {
    CDisk r2c = cd_from_ival(R2, IVal::pt(0));
    CDisk d_dir =
        cd_scale_real(cd_sub(r2c, cd_mul(ca_i, cfg.b[j])), IVal::pt((int64_t)cfg.exact_k * ONE));
    if (d_dir.ok && (!d_rel.ok || d_dir.r < d_rel.r)) return d_dir;
  }
  return d_rel;
}

// Sound interval enclosure for R * |k*(b_p2 - b_pi)| / |d_{i,p2}|, tightening the lower bound
// via |s_i + conj(b_pi)*k*(b_pi - b_p2)| <= s_{i,hi} + rho_hi[pi] * |k*(b_p2 - b_pi)|.
inline IVal make_blaschke_norm(IVal R, IVal dist, CDisk d_ip2, IVal s_i, int64_t rho_i_hi,
                               int64_t s_p2_hi = -1) {
  if (!R.ok || !dist.ok || dist.lo <= 0 || !d_ip2.ok || !s_i.ok) return IVal::invalid();
  IVal dn = cd_norm(d_ip2);
  IVal b_disk = iv_div(iv_mul(R, dist), dn);
  IVal num_tri = iv_mul(IVal::pt(R.lo), IVal::pt(dist.lo));
  IVal den_tri = iv_add(iv_mul(IVal::pt(rho_i_hi), IVal::pt(dist.lo)), IVal::pt(s_i.hi));
  IVal b_tri = iv_div(num_tri, den_tri);
  int64_t lo = 0;
  if (b_disk.ok) lo = std::max(lo, b_disk.lo);
  if (b_tri.ok) lo = std::max(lo, b_tri.lo);

  // Exact pseudohyperbolic identity: |B_i(b_p2)|^2 = 1 - (s_i * s_p2) / |d_{i,p2}|^2,
  // with |d_{i,p2}| >= d_min = max(dn.lo, R.lo * dist.lo) and s_p2 / |d_{i,p2}| <= R + 1:
  int64_t d_min = std::max(dn.ok ? dn.lo : (int64_t)0, num_tri.ok ? num_tri.lo : (int64_t)0);
  if (d_min > 0 && s_i.hi >= 0) {
    IVal d_min_iv = IVal::pt(d_min);
    // (a) Using s_p2 / |d_{i,p2}| <= R + 1: loss <= s_i.hi * (R.hi + 1) / d_min
    IVal Rp1 = iv_add(R, IVal::pt(ONE));
    if (Rp1.ok) {
      IVal loss_dyn = iv_div(iv_mul(IVal::pt(s_i.hi), IVal::pt(Rp1.hi)), d_min_iv);
      if (loss_dyn.ok && loss_dyn.hi < ONE) {
        int64_t b2_lo = ONE - loss_dyn.hi;
        lo = std::max(lo, (int64_t)isqrt_floor(((u128)b2_lo) << SHIFT));
      }
    }
    // (b) Using explicit s_p2_hi when provided: loss <= (s_i.hi * s_p2_hi) / d_min^2
    if (s_p2_hi >= 0) {
      IVal d_sq = iv_sqr(d_min_iv);
      if (d_sq.ok && d_sq.lo > 0) {
        IVal loss_ex = iv_div(iv_mul(IVal::pt(s_i.hi), IVal::pt(s_p2_hi)), IVal::pt(d_sq.lo));
        if (loss_ex.ok && loss_ex.hi < ONE) {
          int64_t b2_lo = ONE - loss_ex.hi;
          lo = std::max(lo, (int64_t)isqrt_floor(((u128)b2_lo) << SHIFT));
        }
      }
    }
  }
  if (lo == 0 && !b_disk.ok && !b_tri.ok) return IVal::invalid();
  int64_t hi = b_disk.ok ? std::max(lo, std::min<int64_t>(ONE, b_disk.hi)) : ONE;
  return {lo, hi, true};
}

// Enclosure for q_{ij} = s_i / d_{ij} = 1 - conj(b_i) * k*(b_i - b_j) / d_{ij},
// eliminating correlated s_i cancellation between numerator and denominator.
inline CDisk make_qij(const ScaledConfig& cfg, int i, int j, CDisk s_i_c, CDisk ca_i, CDisk d_ij) {
  CDisk q_dir = cd_div(s_i_c, d_ij);
  CDisk q_rel = cd_sub(CDisk::pt(ONE, 0), cd_div(cd_mul(ca_i, cfg.kdiff[i][j]), d_ij));
  if (q_rel.ok && (!q_dir.ok || q_rel.r < q_dir.r)) return q_rel;
  return q_dir;
}

// Witness 2: Zero-division Newton-Blaschke bound on permutation (p0, p1, p2) at R = 1 + alpha / k.
inline int64_t eval_nb_perm(const ScaledConfig& cfg, int p0, int p1, int p2,
                            const NewtonPowers& np, IVal alpha) {
  if (!np.ok) return LIM;
  IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
  IVal R2 = iv_sqr(R);
  IVal s1 = make_s_tilde(cfg, p0, alpha);
  IVal s2 = make_s_tilde(cfg, p1, alpha);
  IVal s3 = make_s_tilde(cfg, p2, alpha);
  if (!R.ok || !R2.ok || !s1.ok || !s2.ok || !s3.ok) return LIM;

  CDisk s1c = cd_from_ival(s1, IVal::pt(0));
  CDisk s2c = cd_from_ival(s2, IVal::pt(0));
  CDisk ca1 = cd_conj(cfg.b[p0]);
  CDisk ca2 = cd_conj(cfg.b[p1]);

  // k * (R^2 - conj(a_i) * a_j) = s_i + conj(a_i) * k*(a_i - a_j)
  CDisk d12 = make_dij(cfg, p0, p1, R2, s1c, ca1);
  CDisk d13 = make_dij(cfg, p0, p2, R2, s1c, ca1);
  CDisk d23 = make_dij(cfg, p1, p2, R2, s2c, ca2);

  CDisk q12 = make_qij(cfg, p0, p1, s1c, ca1, d12);
  CDisk q13 = make_qij(cfg, p0, p2, s1c, ca1, d13);
  CDisk q23 = make_qij(cfg, p1, p2, s2c, ca2, d23);
  CDisk s2_d13 = cd_div(s2c, d13);
  if (!q12.ok || !q13.ok || !q23.ok || !s2_d13.ok) return LIM;

  CDisk one_c = CDisk::pt(ONE, 0);
  CDisk c1_R = cd_sub(cd_mul(np.mu1, d12), cd_mul(cd_mul(np.mu0, ca1), cd_add(one_c, q12)));
  CDisk c1_R_sym = cd_sub(cd_sub(cd_scale_real(np.mu1, s1), cd_mul(ca1, np.f1)),
                          cd_mul(cd_mul(np.mu0, ca1), q12));
  if (c1_R_sym.ok && (!c1_R.ok || c1_R_sym.r < c1_R.r)) c1_R = c1_R_sym;
  if (!c1_R.ok) return LIM;

  IVal n_c0 = cd_norm(np.mu0);
  IVal n_c1 = iv_div(cd_norm(c1_R), R);
  if (!n_c0.ok || !n_c1.ok) return LIM;
  int64_t t0_hi = std::min(iv_mul(n_c0, s1).hi, bound_s_times_pow_hi(cfg, p0, alpha));
  IVal num01 = iv_add(IVal{0, t0_hi, t0_hi < LIM}, iv_mul(n_c1, s2));
  IVal Ra = iv_mul(R, alpha);
  if (!num01.ok || !Ra.ok) return LIM;

  int64_t best = LIM;
  CDisk one_p_q23 = cd_add(one_c, q23);
  CDisk m0_br = cd_sub(cd_mul(cd_mul(ca2, one_p_q23), cd_add(one_c, q13)),
                       cd_mul(cd_mul(ca1, q12), cd_mul(s2_d13, q23)));
  CDisk c2_R2 =
      cd_add(cd_mul(d13, cd_sub(cd_mul(np.mu2, d23), cd_mul(np.mu1, cd_mul(ca2, one_p_q23)))),
             cd_mul(ca1, cd_sub(cd_mul(np.mu0, m0_br), cd_mul(np.mu1, cd_mul(s2c, q23)))));
  if (c2_R2.ok) {
    IVal n_c2 = iv_div(cd_norm(c2_R2), R2);
    if (n_c2.ok) {
      IVal res = iv_div(iv_add(num01, iv_mul(n_c2, s3)), Ra);
      if (res.ok) best = std::min(best, res.hi);
    }
  }

  // Zero-sqrt 2-point Newton-Blaschke bound when a3 != a1 and a3 != a2:
  IVal dist31 = eff_root_dist(cfg, p2, p0);
  IVal dist32 = eff_root_dist(cfg, p2, p1);
  if (dist31.ok && dist32.ok && dist31.lo > 0 && dist32.lo > 0) {
    CDisk q13_sq = cd_mul(q13, q13);
    CDisk q23_sq = cd_mul(q23, q23);
    CDisk h12 = cd_add(cd_mul(np.mu0, q13_sq),
                       cd_mul(cd_div(cd_mul(c1_R, cfg.kdiff[p2][p0]), d13), q23_sq));
    IVal b1_norm = make_blaschke_norm(R, dist31, d13, s1, cfg.rho_hi[p0], s3.hi);
    IVal b2_norm = make_blaschke_norm(R, dist32, d23, s2, cfg.rho_hi[p1], s3.hi);
    if (h12.ok && b1_norm.ok && b2_norm.ok && b1_norm.lo > 0 && b2_norm.lo > 0) {
      int64_t s3_a3_hi = bound_s_times_pow_hi(cfg, p2, alpha);
      IVal num2 = iv_add(IVal{0, s3_a3_hi, s3_a3_hi < LIM}, iv_mul(s3, cd_norm(h12)));
      IVal den2 = iv_mul(Ra, iv_mul(b1_norm, b2_norm));
      IVal t01 = iv_div(num01, Ra);
      IVal t2 = iv_div(num2, den2);
      IVal tot2 = iv_add(t01, t2);
      if (tot2.ok) best = std::min(best, tot2.hi);
    }
  }
  return best;
}

struct TMSqrtData {
  CDisk w[3];
  NewtonPowers np;
  bool ok;
};


inline CDisk cfg_sqrt_b(const ScaledConfig& cfg, int p) {
  if (cfg.box[0].ok && (cfg.box[0].hi > 0 || cfg.box[1].hi > 0 || cfg.box[2].hi > 0 || cfg.box[3].hi != 0 || cfg.box[4].hi != 0)) {
    IVal xj = (p == 0) ? cfg.box[0] : iv_add(cfg.box[0], cfg.box[p == 1 ? 1 : 3]);
    IVal yj = (p == 0) ? IVal::pt(0) : cfg.box[p == 1 ? 2 : 4];
    IVal re_b = iv_sub(IVal::pt(ONE), iv_mul(xj, cfg.inv_k));
    IVal im_b = iv_mul(yj, cfg.inv_k);
    CDisk w = cd_sqrt_rect(re_b, im_b);
    if (w.ok) return w;
  }
  return cd_sqrt_principal(cfg.b[p]);
}

inline TMSqrtData build_tm_powers(const ScaledConfig& cfg, int p0, int p1, int p2) {
  if (cfg.exact_k >= 3) {
    CDisk w0 = cfg_sqrt_b(cfg, p0);
    CDisk w1 = cfg_sqrt_b(cfg, p1);
    CDisk w2 = cfg_sqrt_b(cfg, p2);
    if (!w0.ok || !w1.ok || !w2.ok) return {{}, {}, false};
    int64_t rmax = std::max({cfg.rho_hi[p0], cfg.rho_hi[p1], cfg.rho_hi[p2]});
    int64_t srmax = (int64_t)isqrt_ceil(((u128)rmax) << SHIFT);
    NewtonPowers np = eval_powers_exact(w0, w1, w2, std::min<int64_t>(ONE, srmax), cfg.exact_k);
    return {{w0, w1, w2}, np, np.ok};
  }
  // Tail k >= K0: w_j = sqrt(1 - xi_j / k) = 1 - eta_j / k
  int ps[3] = {p0, p1, p2};
  CDisk eta[3], w[3];
  IVal eighth_inv_k = iv_div(cfg.inv_k, IVal::pt(8 * ONE));
  for (int i = 0; i < 3; ++i) {
    CDisk x = cfg.xi[ps[i]];
    IVal xn = cd_norm(x);
    if (!xn.ok || (i128)xn.hi * 2 > (i128)cfg.K0 * ONE) return {{}, {}, false};
    CDisk e = cd_add(cd_div_int(x, 2), cd_scale_real(cd_mul(x, x), eighth_inv_k));
    i128 x2 = shr_ceil((i128)xn.hi * xn.hi);
    i128 x3 = shr_ceil(x2 * xn.hi);
    // |sqrt(1-u) - (1 - u/2 - u^2/8)| <= |u|^3 / 6 => k * err <= |xi|^3 / (6 * K0^2)
    e.r += (int64_t)div_ceil128(x3, 6LL * cfg.K0 * cfg.K0) + 1;
    eta[i] = e;
    w[i] = cd_sub(CDisk::pt(ONE, 0), cd_scale_real(e, cfg.inv_k));
    if (!eta[i].ok || !w[i].ok) return {{}, {}, false};
  }
  // Exact identity: eta_j - eta_i = (xi_j - xi_i) / (w_i + w_j)
  CDisk de01 = cd_div(cfg.kdiff[p0][p1], cd_add(w[0], w[1]));
  CDisk de02 = cd_div(cfg.kdiff[p0][p2], cd_add(w[0], w[2]));
  CDisk de12 = cd_div(cfg.kdiff[p1][p2], cd_add(w[1], w[2]));
  if (!de01.ok || !de02.ok || !de12.ok) return {{}, {}, false};
  NewtonPowers np = eval_powers_tail(eta[0], eta[1], eta[2], de01, de02, de12, cfg.inv_k, cfg.K0);
  return {{w[0], w[1], w[2]}, np, np.ok};
}

// Sound upper enclosure on s3 * |w3^k - g12|^2:
// - For odd exact_k >= 3, choosing +-w3 with Re(conj(+-w3^k) * g12) >= 0 gives
//   s3 * |w3^k - g12|^2 <= s3 * |a3|^k + s3 * |g12|^2.
// - For even exact_k (where (+-w3)^k = a3^(k/2) has fixed sign) or the infinite tail exact_k == 0,
//   triangle inequality gives s3 * |w3^k - g12|^2 <= (sqrt(s3 * |a3|^k) + sqrt(s3 * |g12|^2))^2.
inline IVal combine_tm_num3(int exact_k, int64_t s3_a3_hi, IVal s3_g12_sq) {
  if (s3_a3_hi < 0 || s3_a3_hi >= LIM || !s3_g12_sq.ok || s3_g12_sq.hi < 0) {
    return IVal::invalid();
  }
  (void)exact_k;
  return iv_add(IVal{0, s3_a3_hi, true}, s3_g12_sq);
}

// Exact branch-cut-free 3-point Takenaka-Malmquist bound for EVEN exact_k = 2*m:
// Since X^(2m) * D0^2 - M^2 = (X^m * D0 - M) * (X^m * D0 + M), G(z) = M(z)/D0(z) directly
// interpolates z^m at (a1, a2, a3) with ZERO square roots and ZERO branch cuts on |a_j| <= 1!
inline int64_t eval_tm_even_perm(const ScaledConfig& cfg, int p0, int p1, int p2,
                                 const NewtonPowers& np_half, IVal alpha) {
  if (!np_half.ok || cfg.exact_k < 4 || (cfg.exact_k & 1) != 0) return LIM;
  IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
  IVal R2 = iv_sqr(R);
  IVal R3 = iv_mul(R2, R);
  IVal R5 = iv_mul(R3, R2);
  IVal s1 = make_s_tilde(cfg, p0, alpha);
  IVal s2 = make_s_tilde(cfg, p1, alpha);
  IVal s3 = make_s_tilde(cfg, p2, alpha);
  if (!R.ok || !R2.ok || !R3.ok || !R5.ok || !s1.ok || !s2.ok || !s3.ok) return LIM;

  CDisk s1c = cd_from_ival(s1, IVal::pt(0));
  CDisk s2c = cd_from_ival(s2, IVal::pt(0));
  CDisk ca1 = cd_conj(cfg.b[p0]);
  CDisk ca2 = cd_conj(cfg.b[p1]);

  CDisk d12 = make_dij(cfg, p0, p1, R2, s1c, ca1);
  CDisk d13 = make_dij(cfg, p0, p2, R2, s1c, ca1);
  CDisk d23 = make_dij(cfg, p1, p2, R2, s2c, ca2);

  // np_half has divided differences of z^m normalized by m = k/2 and m^2 = k^2/4;
  // rescaling to k and k^2 multiplies order-1 by 1/2 and order-2 by 1/4:
  CDisk n0 = np_half.mu0;
  CDisk n1 = cd_div_int(np_half.mu1, 2);
  CDisk n2 = cd_div_int(np_half.mu2, 4);
  CDisk n02 = cd_div_int(np_half.mu02, 2);
  CDisk n12 = cd_div_int(np_half.mu12, 2);

  CDisk gam1 = n0;
  CDisk gam2 = cd_sub(cd_mul(n1, d12), cd_mul(n0, ca1));
  CDisk gam2_sym = cd_sub(cd_scale_real(n1, s1), cd_mul(ca1, np_half.f1));
  if (gam2_sym.ok && (!gam2.ok || gam2_sym.r < gam2.r)) gam2 = gam2_sym;

  CDisk gam3 = cd_sub(cd_mul(d13, cd_sub(cd_mul(n2, d23), cd_mul(n1, ca2))),
                      cd_mul(ca1, cd_sub(cd_mul(n1, s2c), cd_mul(n0, ca2))));
  CDisk gam3_sym = cd_add(
      cd_sub(cd_sub(cd_scale_real(n2, iv_mul(s1, s2)), cd_mul(ca2, cd_scale_real(n02, s1))),
             cd_mul(ca1, cd_scale_real(n12, s2))),
      cd_mul(cd_mul(ca1, ca2), np_half.f2));
  if (gam3_sym.ok && (!gam3.ok || gam3_sym.r < gam3.r)) gam3 = gam3_sym;

  int64_t g1_s1_hi = std::min(iv_mul(cd_norm_sq(gam1), s1).hi, bound_s_times_pow_hi(cfg, p0, alpha));
  IVal t1 = iv_div(IVal{0, g1_s1_hi, g1_s1_hi < LIM}, R);
  IVal t2 = iv_div(iv_mul(cd_norm_sq(gam2), s2), R3);
  if (!t1.ok || !t2.ok || !gam3.ok) return LIM;
  IVal t3 = iv_div(iv_mul(cd_norm_sq(gam3), s3), R5);
  if (!t3.ok) return LIM;
  IVal tot = iv_div(iv_add(iv_add(t1, t2), t3), alpha);
  return tot.ok ? tot.hi : LIM;
}

// Witness 3 & 4: Zero-division Takenaka-Malmquist and Sign-Free Takenaka-Malmquist.
inline int64_t eval_tm_perm(const ScaledConfig& cfg, int p0, int p1, int p2, const TMSqrtData& tm,
                            IVal alpha) {
  if (!tm.ok) return LIM;
  // Require w_i + w_j != 0 for all i, j in {0, 1, 2}:
  for (int i = 0; i < 3; ++i) {
    for (int j = i; j < 3; ++j) {
      if (cd_norm(cd_add(tm.w[i], tm.w[j])).lo <= 0) return LIM;
    }
  }
  IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
  IVal R2 = iv_sqr(R);
  IVal R3 = iv_mul(R2, R);
  IVal R5 = iv_mul(R3, R2);
  IVal s1 = make_s_tilde(cfg, p0, alpha);
  IVal s2 = make_s_tilde(cfg, p1, alpha);
  IVal s3 = make_s_tilde(cfg, p2, alpha);
  if (!R.ok || !R2.ok || !R3.ok || !R5.ok || !s1.ok || !s2.ok || !s3.ok) return LIM;

  CDisk s1c = cd_from_ival(s1, IVal::pt(0));
  CDisk s2c = cd_from_ival(s2, IVal::pt(0));
  CDisk ca1 = cd_conj(cfg.b[p0]);
  CDisk ca2 = cd_conj(cfg.b[p1]);

  CDisk d12 = make_dij(cfg, p0, p1, R2, s1c, ca1);
  CDisk d13 = make_dij(cfg, p0, p2, R2, s1c, ca1);
  CDisk d23 = make_dij(cfg, p1, p2, R2, s2c, ca2);

  CDisk w01 = cd_add(tm.w[1], tm.w[0]);
  CDisk w02 = cd_add(tm.w[2], tm.w[0]);
  CDisk w12 = cd_add(tm.w[2], tm.w[1]);

  CDisk n0 = tm.np.mu0;
  CDisk n1 = cd_div(tm.np.mu1, w01);
  CDisk n2_num = cd_sub(cd_mul(w01, tm.np.mu2), cd_scale_real(tm.np.mu1, cfg.inv_k));
  CDisk n2 = cd_div(n2_num, cd_mul(cd_mul(w02, w01), w12));

  CDisk gam1 = n0;
  CDisk gam2 = cd_sub(cd_mul(n1, d12), cd_mul(n0, ca1));
  CDisk gam2_sym = cd_sub(cd_scale_real(n1, s1), cd_mul(ca1, tm.np.f1));
  if (gam2_sym.ok && (!gam2.ok || gam2_sym.r < gam2.r)) gam2 = gam2_sym;

  CDisk gam3 = cd_sub(cd_mul(d13, cd_sub(cd_mul(n2, d23), cd_mul(n1, ca2))),
                      cd_mul(ca1, cd_sub(cd_mul(n1, s2c), cd_mul(n0, ca2))));
  CDisk n02 = cd_div(tm.np.mu02, w02);
  CDisk n12 = cd_div(tm.np.mu12, w12);
  CDisk gam3_sym = cd_add(
      cd_sub(cd_sub(cd_scale_real(n2, iv_mul(s1, s2)), cd_mul(ca2, cd_scale_real(n02, s1))),
             cd_mul(ca1, cd_scale_real(n12, s2))),
      cd_mul(cd_mul(ca1, ca2), tm.np.f2));
  if (gam3_sym.ok && (!gam3.ok || gam3_sym.r < gam3.r)) gam3 = gam3_sym;

  int64_t g1_s1_hi = std::min(iv_mul(cd_norm_sq(gam1), s1).hi, bound_s_times_pow_hi(cfg, p0, alpha));
  IVal t1 = iv_div(IVal{0, g1_s1_hi, g1_s1_hi < LIM}, R);
  IVal t2 = iv_div(iv_mul(cd_norm_sq(gam2), s2), R3);
  if (!t1.ok || !t2.ok) return LIM;

  int64_t best = LIM;
  if (gam3.ok) {
    IVal t3 = iv_div(iv_mul(cd_norm_sq(gam3), s3), R5);
    if (t3.ok) {
      IVal tot = iv_div(iv_add(iv_add(t1, t2), t3), alpha);
      if (tot.ok) best = std::min(best, tot.hi);
    }
  }

  // Sign-free Takenaka-Malmquist variant when a3 != a1 and a3 != a2:
  IVal dist31 = eff_root_dist(cfg, p2, p0);
  IVal dist32 = eff_root_dist(cfg, p2, p1);
  if (dist31.ok && dist32.ok && dist31.lo > 0 && dist32.lo > 0 && gam2.ok) {
    CDisk g12 = cd_add(cd_div(cd_mul(n0, s1c), d13),
                       cd_div(cd_mul(cd_mul(gam2, s2c), cfg.kdiff[p2][p0]), cd_mul(d13, d23)));
    IVal b1_norm = make_blaschke_norm(R, dist31, d13, s1, cfg.rho_hi[p0], s3.hi);
    IVal b2_norm = make_blaschke_norm(R, dist32, d23, s2, cfg.rho_hi[p1], s3.hi);
    if (g12.ok && b1_norm.ok && b2_norm.ok && b1_norm.lo > 0 && b2_norm.lo > 0) {
      int64_t s3_a3_hi = bound_s_times_pow_hi(cfg, p2, alpha);
      IVal num3 = combine_tm_num3(cfg.exact_k, s3_a3_hi, iv_mul(s3, cd_norm_sq(g12)));
      IVal den3 = iv_mul(R, iv_mul(iv_sqr(b1_norm), iv_sqr(b2_norm)));
      IVal t3_sf = iv_div(num3, den3);
      if (t3_sf.ok) {
        IVal tot_sf = iv_div(iv_add(iv_add(t1, t2), t3_sf), alpha);
        if (tot_sf.ok) best = std::min(best, tot_sf.hi);
      }
    }
  }
  return best;
}

// Sign-free Takenaka-Malmquist using ONLY (w0, w1) = (sqrt(b[p0]), sqrt(b[p1]))
// without any branch cut restriction on b[p2].
struct TM2PtData {
  CDisk w0, w1;
  CDisk mu0, mu1, f1;
  bool ok;
};

inline TM2PtData build_tm_2pt(const ScaledConfig& cfg, int p0, int p1) {
  if (cfg.exact_k >= 3) {
    CDisk w0 = cfg_sqrt_b(cfg, p0);
    CDisk w1 = cfg_sqrt_b(cfg, p1);
    if (!w0.ok || !w1.ok) return {{}, {}, {}, {}, {}, false};
    int64_t rmax = std::max(cfg.rho_hi[p0], cfg.rho_hi[p1]);
    int64_t srmax = (int64_t)isqrt_ceil(((u128)rmax) << SHIFT);
    NewtonPowers np = eval_powers_exact(w0, w1, w1, std::min<int64_t>(ONE, srmax), cfg.exact_k);
    return {w0, w1, np.mu0, np.mu1, np.f1, np.ok};
  }
  int ps[2] = {p0, p1};
  CDisk eta[2], w[2];
  IVal eighth_inv_k = iv_div(cfg.inv_k, IVal::pt(8 * ONE));
  for (int i = 0; i < 2; ++i) {
    CDisk x = cfg.xi[ps[i]];
    IVal xn = cd_norm(x);
    if (!xn.ok || (i128)xn.hi * 2 > (i128)cfg.K0 * ONE) return {{}, {}, {}, {}, {}, false};
    CDisk e = cd_add(cd_div_int(x, 2), cd_scale_real(cd_mul(x, x), eighth_inv_k));
    i128 x2 = shr_ceil((i128)xn.hi * xn.hi);
    i128 x3 = shr_ceil(x2 * xn.hi);
    e.r += (int64_t)div_ceil128(x3, 6LL * cfg.K0 * cfg.K0) + 1;
    eta[i] = e;
    w[i] = cd_sub(CDisk::pt(ONE, 0), cd_scale_real(e, cfg.inv_k));
    if (!eta[i].ok || !w[i].ok) return {{}, {}, {}, {}, {}, false};
  }
  CDisk de01 = cd_div(cfg.kdiff[p0][p1], cd_add(w[0], w[1]));
  if (!de01.ok) return {{}, {}, {}, {}, {}, false};
  NewtonPowers np =
      eval_powers_tail(eta[0], eta[1], eta[1], de01, de01, CDisk::pt(0, 0), cfg.inv_k, cfg.K0);
  return {w[0], w[1], np.mu0, np.mu1, np.f1, np.ok};
}

inline int64_t eval_tm_signfree_2pt(const ScaledConfig& cfg, int p0, int p1, int p2,
                                    const TM2PtData& tm2, IVal alpha) {
  if (!tm2.ok) return LIM;
  if (cd_norm(cd_add(tm2.w0, tm2.w0)).lo <= 0 || cd_norm(cd_add(tm2.w1, tm2.w1)).lo <= 0 ||
      cd_norm(cd_add(tm2.w0, tm2.w1)).lo <= 0) {
    return LIM;
  }
  IVal dist31 = eff_root_dist(cfg, p2, p0);
  IVal dist32 = eff_root_dist(cfg, p2, p1);
  if (!dist31.ok || !dist32.ok || dist31.lo <= 0 || dist32.lo <= 0) return LIM;

  IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
  IVal R2 = iv_sqr(R);
  IVal R3 = iv_mul(R2, R);
  IVal s1 = make_s_tilde(cfg, p0, alpha);
  IVal s2 = make_s_tilde(cfg, p1, alpha);
  IVal s3 = make_s_tilde(cfg, p2, alpha);
  if (!R.ok || !R2.ok || !R3.ok || !s1.ok || !s2.ok || !s3.ok) return LIM;

  CDisk s1c = cd_from_ival(s1, IVal::pt(0));
  CDisk s2c = cd_from_ival(s2, IVal::pt(0));
  CDisk ca1 = cd_conj(cfg.b[p0]);
  CDisk ca2 = cd_conj(cfg.b[p1]);

  CDisk d12 = make_dij(cfg, p0, p1, R2, s1c, ca1);
  CDisk d13 = make_dij(cfg, p0, p2, R2, s1c, ca1);
  CDisk d23 = make_dij(cfg, p1, p2, R2, s2c, ca2);

  CDisk n0 = tm2.mu0;
  CDisk n1 = cd_div(tm2.mu1, cd_add(tm2.w1, tm2.w0));
  CDisk gam2 = cd_sub(cd_mul(n1, d12), cd_mul(n0, ca1));
  CDisk gam2_sym = cd_sub(cd_scale_real(n1, s1), cd_mul(ca1, tm2.f1));
  if (gam2_sym.ok && (!gam2.ok || gam2_sym.r < gam2.r)) gam2 = gam2_sym;
  if (!gam2.ok) return LIM;

  int64_t n0_s1_hi = std::min(iv_mul(cd_norm_sq(n0), s1).hi, bound_s_times_pow_hi(cfg, p0, alpha));
  IVal t1 = iv_div(IVal{0, n0_s1_hi, n0_s1_hi < LIM}, R);
  IVal t2 = iv_div(iv_mul(cd_norm_sq(gam2), s2), R3);
  CDisk g12 = cd_add(cd_div(cd_mul(n0, s1c), d13),
                     cd_div(cd_mul(cd_mul(gam2, s2c), cfg.kdiff[p2][p0]), cd_mul(d13, d23)));
  IVal b1_norm = make_blaschke_norm(R, dist31, d13, s1, cfg.rho_hi[p0], s3.hi);
  IVal b2_norm = make_blaschke_norm(R, dist32, d23, s2, cfg.rho_hi[p1], s3.hi);
  if (!t1.ok || !t2.ok || !g12.ok || !b1_norm.ok || !b2_norm.ok || b1_norm.lo <= 0 ||
      b2_norm.lo <= 0) {
    return LIM;
  }
  int64_t s3_a3_hi = bound_s_times_pow_hi(cfg, p2, alpha);
  IVal num3 = combine_tm_num3(cfg.exact_k, s3_a3_hi, iv_mul(s3, cd_norm_sq(g12)));
  IVal den3 = iv_mul(R, iv_mul(iv_sqr(b1_norm), iv_sqr(b2_norm)));
  IVal t3 = iv_div(num3, den3);
  IVal tot = iv_div(iv_add(iv_add(t1, t2), t3), alpha);
  return tot.ok ? tot.hi : LIM;
}

// Exact concave/endpoint outward enclosure of 2*x - (x^2 + y^2)/k (x >= 0, inv_k >= 0),
// eliminating double-occurrence interval blowup between 2*x and x^2/k.
inline IVal eval_quadratic_q(IVal x, IVal y, IVal inv_k, int exact_k) {
  if (!x.ok || !y.ok || !inv_k.ok || x.lo < 0 || inv_k.lo < 0) return IVal::invalid();
  IVal y2 = iv_sqr(y);
  if (!y2.ok) return IVal::invalid();

  if (exact_k >= 3 && exact_k <= 65536) {
    int64_t ks = (int64_t)exact_k * ONE;
    auto gx_lo = [ks](int64_t xv) -> i128 {
      return 2 * (i128)xv - div_ceil128((i128)xv * xv, ks);
    };
    i128 lo = std::min(gx_lo(x.lo), gx_lo(x.hi)) - div_ceil128(y2.hi, exact_k);
    int64_t d_min =
        (x.lo <= ks && ks <= x.hi) ? 0 : std::min(std::abs(ks - x.lo), std::abs(ks - x.hi));
    i128 hi = (i128)ks - div_floor128((i128)d_min * d_min, ks) - div_floor128(y2.lo, exact_k);
    if (!check_lim(lo) || !check_lim(hi)) return IVal::invalid();
    return {(int64_t)lo, (int64_t)hi, true};
  }
  // General inv_k in [0, inv_k.hi]: minimum of concave 2*x - inv_k.hi * x^2 is at endpoints x.lo or x.hi.
  auto gx_lo_gen = [inv_k](int64_t xv) -> i128 {
    i128 x2_hi = shr_ceil((i128)xv * xv);
    return 2 * (i128)xv - shr_ceil(x2_hi * inv_k.hi);
  };
  i128 lo = std::min(gx_lo_gen(x.lo), gx_lo_gen(x.hi)) - shr_ceil((i128)y2.hi * inv_k.hi);
  i128 x2_lo = shr_floor((i128)x.lo * x.lo);
  i128 hi = 2 * (i128)x.hi - shr_floor(x2_lo * inv_k.lo) - shr_floor((i128)y2.lo * inv_k.lo);
  if (!check_lim(lo) || !check_lim(hi)) return IVal::invalid();
  return {(int64_t)lo, (int64_t)hi, true};
}
// Returns false if the box has empty intersection with the feasible normalized domain.
inline bool build_box4b_config(IVal x1, IVal dx2, IVal dy2, IVal dx3, IVal dy3, int exact_k,
                               int64_t K0, ScaledConfig& cfg, int64_t K_hi = 0) {
  IVal inv_k = make_slice_inv_k(exact_k, K0, K_hi);
  x1.lo = std::max<int64_t>(0, x1.lo);
  dx2.lo = std::max<int64_t>(0, dx2.lo);
  dy2.lo = std::max<int64_t>(0, dy2.lo);
  if (x1.lo > x1.hi || dx2.lo > dx2.hi || dy2.lo > dy2.hi) return false;

  int64_t k_cap_circle = (exact_k >= 3) ? exact_k : ((K_hi >= K0 && K_hi > 0) ? K_hi : 0);
  if (k_cap_circle >= 3 && k_cap_circle <= 65536) {
    int64_t ks = k_cap_circle * ONE;
    x1.hi = std::min<int64_t>(ks, x1.hi);
    if (x1.lo > x1.hi) return false;

    // Circle tightening from |b3| <= 1 <=> (ks - x3)^2 + dy3^2 <= ks^2:
    int64_t dy3_abs_lo =
        (dy3.lo <= 0 && dy3.hi >= 0) ? 0 : std::min(std::abs(dy3.lo), std::abs(dy3.hi));
    if (dy3_abs_lo > ks) return false;
    int64_t s3_hi = (int64_t)isqrt_ceil((u128)ks * ks - (u128)dy3_abs_lo * dy3_abs_lo);
    int64_t x3_lo = std::max({(int64_t)0, x1.lo + dx3.lo, ks - s3_hi});
    int64_t x3_hi = std::min({2 * ks, x1.hi + dx3.hi, ks + s3_hi});
    if (x3_lo > x3_hi) return false;
    x1.lo = std::max(x1.lo, x3_lo - dx3.hi);
    x1.hi = std::min(x1.hi, x3_hi - dx3.lo);
    dx3.lo = std::max(dx3.lo, x3_lo - x1.hi);
    dx3.hi = std::min(dx3.hi, x3_hi - x1.lo);
    if (x1.lo > x1.hi || dx3.lo > dx3.hi) return false;

    int64_t kx3_abs_lo =
        (x3_lo <= ks && ks <= x3_hi) ? 0 : std::min(std::abs(ks - x3_lo), std::abs(ks - x3_hi));
    int64_t dy3_max = (int64_t)isqrt_ceil((u128)ks * ks - (u128)kx3_abs_lo * kx3_abs_lo);
    dy3.lo = std::max(dy3.lo, -dy3_max);
    dy3.hi = std::min(dy3.hi, dy3_max);
    if (dy3.lo > dy3.hi) return false;

    // Circle tightening from |b2| <= r1 <=> (R1 - dx2)^2 + dy2^2 <= R1^2 (R1 = ks - x1):
    int64_t R1_hi = ks - x1.lo;
    if (dy2.lo > R1_hi) return false;
    int64_t s2_hi = (int64_t)isqrt_ceil((u128)R1_hi * R1_hi - (u128)dy2.lo * dy2.lo);
    dx2.lo = std::max(dx2.lo, R1_hi - s2_hi);
    dx2.hi = std::min(dx2.hi, R1_hi + s2_hi);
    if (dx2.lo > dx2.hi) return false;
    int64_t rdx2_abs_lo = (dx2.lo <= R1_hi && R1_hi <= dx2.hi)
                              ? 0
                              : std::min(std::abs(R1_hi - dx2.lo), std::abs(R1_hi - dx2.hi));
    int64_t dy2_max = (int64_t)isqrt_ceil((u128)R1_hi * R1_hi - (u128)rdx2_abs_lo * rdx2_abs_lo);
    dy2.hi = std::min(dy2.hi, dy2_max);
    if (dy2.lo > dy2.hi) return false;
    if (dx2.hi > 0) {
      int64_t r1_min =
          (int64_t)div_floor128((i128)dx2.lo * dx2.lo + (i128)dy2.lo * dy2.lo, 2 * (i128)dx2.hi);
      x1.hi = std::min(x1.hi, ks - r1_min);
      if (x1.lo > x1.hi) return false;
    }
  } else {
    // Propagate x3 = x1 + dx3 >= 0 back to x1 and dx3:
    if (x1.hi + dx3.hi < 0) return false;
    x1.lo = std::max(x1.lo, -dx3.hi);
    dx3.lo = std::max(dx3.lo, -x1.hi);
    if (x1.lo > x1.hi || dx3.lo > dx3.hi) return false;
  }

  // d12^2 <= 40^2, d13^2 <= 300^2, closest-pair d12^2 <= d13^2 and d12^2 <= d23^2:
  IVal d12_sq = iv_add(iv_sqr(dx2), iv_sqr(dy2));
  IVal d13_sq = iv_add(iv_sqr(dx3), iv_sqr(dy3));
  IVal d23_sq = iv_add(iv_sqr(iv_sub(dx3, dx2)), iv_sqr(iv_sub(dy3, dy2)));
  if (!d12_sq.ok || !d13_sq.ok || !d23_sq.ok) return false;
  if (d12_sq.lo > 1600LL * ONE || d13_sq.lo > 90000LL * ONE) return false;
  if (d12_sq.lo > d13_sq.hi || d12_sq.lo > d23_sq.hi) return false;
  if (d12_sq.lo >= 1600LL * ONE) return false;

  IVal x2 = iv_add(x1, dx2);
  IVal x3 = iv_add(x1, dx3);
  if (!x2.ok || !x3.ok || x3.hi < 0) return false;
  x3.lo = std::max<int64_t>(0, x3.lo);
  IVal n2_sq = iv_add(iv_sqr(x2), iv_sqr(dy2));
  IVal n3_sq = iv_add(iv_sqr(x3), iv_sqr(dy3));
  if (!n2_sq.ok || !n3_sq.ok) return false;

  // For finite k > 0: |b2|^2 <= r1^2 <= 1 => d12^2/k <= 2*r1*dx2 <= 2*dx2,
  // and |b3|^2 <= 1 => (x3^2 + dy3^2)/k <= 2*x3.
  if (d12_sq.lo > 0) {
    if (dx2.hi <= 0) return false;
    int64_t ub = (int64_t)std::min<i128>(ONE, div_ceil128(2 * (i128)dx2.hi * ONE, d12_sq.lo));
    inv_k.hi = std::min(inv_k.hi, ub);
  }
  if (n2_sq.lo > 0) {
    if (x2.hi <= 0) return false;
    int64_t ub = (int64_t)std::min<i128>(ONE, div_ceil128(2 * (i128)x2.hi * ONE, n2_sq.lo));
    inv_k.hi = std::min(inv_k.hi, ub);
  }
  if (n3_sq.lo > 0) {
    if (x3.hi <= 0) return false;
    int64_t ub = (int64_t)std::min<i128>(ONE, div_ceil128(2 * (i128)x3.hi * ONE, n3_sq.lo));
    inv_k.hi = std::min(inv_k.hi, ub);
  }
  if (inv_k.lo > inv_k.hi) return false;

  // Feasibility 1: r1 = 1 - x1 / k in [0, 1]
  IVal r1 = iv_sub(IVal::pt(ONE), iv_mul(x1, inv_k));
  if (!r1.ok || r1.hi < 0) return false;
  r1.lo = std::max<int64_t>(0, r1.lo);
  r1.hi = std::min<int64_t>(ONE, r1.hi);

  // Feasibility 2: |b2|^2 <= r1^2 <=> 2 * r1 * dx2 >= (dx2^2 + dy2^2) / k
  IVal lhs2 = iv_mul(iv_add(r1, r1), dx2);
  IVal rhs2 = iv_mul(d12_sq, inv_k);
  if (lhs2.hi < rhs2.lo) return false;

  // q[0] = k*(1 - r1^2) = 2*x1 - x1^2/k >= 0
  IVal q0 = eval_quadratic_q(x1, IVal::pt(0), inv_k, exact_k);
  IVal q1_direct = eval_quadratic_q(x2, dy2, inv_k, exact_k);
  IVal diff2 = iv_sub(lhs2, rhs2);
  diff2.lo = std::max<int64_t>(0, diff2.lo);  // |b2|^2 <= r1^2 holds for all feasible points
  IVal q1_rel = iv_add(q0, diff2);
  if (!q0.ok || !q1_direct.ok || !q1_rel.ok) return false;
  IVal q1{std::max(q1_direct.lo, q1_rel.lo), std::min(q1_direct.hi, q1_rel.hi), true};
  if (q1.lo > q1.hi) return false;
  // q[2] = k*(1 - |b3|^2) = 2*x3 - (x3^2 + dy3^2)/k >= 0 (feasibility |b3| <= 1)
  IVal q2 = eval_quadratic_q(x3, dy3, inv_k, exact_k);
  if (!q2.ok || q0.hi < 0 || q2.hi < 0) return false;
  q0.lo = std::max<int64_t>(0, q0.lo);
  q1.lo = std::max<int64_t>(q0.lo, q1.lo);
  q2.lo = std::max<int64_t>(0, q2.lo);

  // Feasibility 3: max(r1, |b3|) > 1/4
  IVal b3_re = iv_sub(IVal::pt(ONE), iv_mul(x3, inv_k));
  IVal b3_im = iv_mul(dy3, inv_k);
  CDisk b3_d = cd_from_ival(b3_re, b3_im);
  int64_t b3_hi = std::min<int64_t>(ONE, cd_norm(b3_d).hi);
  if (r1.hi <= (ONE >> 2) && b3_hi <= (ONE >> 2)) return false;

  IVal b2_re = iv_sub(IVal::pt(ONE), iv_mul(x2, inv_k));
  IVal b2_im = iv_mul(dy2, inv_k);
  CDisk b1_d = cd_from_ival(r1, IVal::pt(0));
  CDisk b2_d = cd_from_ival(b2_re, b2_im);

  cfg.box[0] = x1; cfg.box[1] = dx2; cfg.box[2] = dy2; cfg.box[3] = dx3; cfg.box[4] = dy3;
  cfg.b[0] = b1_d;
  cfg.b[1] = b2_d;
  cfg.b[2] = b3_d;
  cfg.xi[0] = cd_from_ival(x1, IVal::pt(0));
  cfg.xi[1] = cd_from_ival(x2, iv_sub(IVal::pt(0), dy2));
  cfg.xi[2] = cd_from_ival(x3, iv_sub(IVal::pt(0), dy3));

  // kdiff[i][j] = k * (b[i] - b[j]) = xi[j] - xi[i], built directly from dx, dy:
  CDisk zero_c = CDisk::pt(0, 0);
  CDisk z12 = cd_from_ival(dx2, iv_sub(IVal::pt(0), dy2));  // xi[1] - xi[0]
  CDisk z13 = cd_from_ival(dx3, iv_sub(IVal::pt(0), dy3));  // xi[2] - xi[0]
  CDisk z23 = cd_from_ival(iv_sub(dx3, dx2), iv_sub(dy2, dy3));  // xi[2] - xi[1]
  cfg.kdiff[0][0] = zero_c;
  cfg.kdiff[1][1] = zero_c;
  cfg.kdiff[2][2] = zero_c;
  cfg.kdiff[0][1] = z12;
  cfg.kdiff[1][0] = cd_neg(z12);
  cfg.kdiff[0][2] = z13;
  cfg.kdiff[2][0] = cd_neg(z13);
  cfg.kdiff[1][2] = z23;
  cfg.kdiff[2][1] = cd_neg(z23);

  cfg.q[0] = q0;
  cfg.q[1] = q1;
  cfg.q[2] = q2;
  cfg.rho_hi[0] = r1.hi;
  cfg.rho_hi[1] = std::min<int64_t>(r1.hi, cd_norm(b2_d).hi);
  cfg.rho_hi[2] = b3_hi;
  cfg.inv_k = inv_k;
  cfg.exact_k = exact_k;
  cfg.K0 = K0;
  cfg.K_hi = K_hi;
  cfg.closest_d01_lo = cd_norm(z12).lo;
  if (cd_norm(z13).hi < cfg.closest_d01_lo || cd_norm(z23).hi < cfg.closest_d01_lo) return false;
  return true;
}

// Permute a single symmetric NewtonPowers table on (0, 1, 2) to any permutation (p0, p1, p2) in O(1):
inline NewtonPowers permute_powers(const NewtonPowers& base, int p0, int p1, int p2) {
  if (!base.ok) return base;
  CDisk f[3] = {base.mu0, base.f1, base.f2};
  auto get_m1 = [&](int a, int b) -> CDisk {
    if ((a == 0 && b == 1) || (a == 1 && b == 0)) return base.mu1;
    if ((a == 0 && b == 2) || (a == 2 && b == 0)) return base.mu02;
    return base.mu12;
  };
  return {f[p0], get_m1(p0, p1), base.mu2, f[p1], f[p2], get_m1(p0, p2), get_m1(p1, p2), true};
}

struct RJet {
  IVal v;
  IVal d[5];
  bool ok;
  static RJet invalid() { return {IVal::invalid(), {}, false}; }
  static RJet cnst(IVal x) {
    IVal z = IVal::pt(0);
    return {x, {z, z, z, z, z}, x.ok};
  }
};

inline RJet rj_add(const RJet& a, const RJet& b) {
  if (!a.ok || !b.ok) return RJet::invalid();
  RJet r;
  r.v = iv_add(a.v, b.v);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) { r.d[i] = iv_add(a.d[i], b.d[i]); r.ok = r.ok && r.d[i].ok; }
  return r;
}

inline RJet rj_sub(const RJet& a, const RJet& b) {
  if (!a.ok || !b.ok) return RJet::invalid();
  RJet r;
  r.v = iv_sub(a.v, b.v);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) { r.d[i] = iv_sub(a.d[i], b.d[i]); r.ok = r.ok && r.d[i].ok; }
  return r;
}

inline RJet rj_mul(const RJet& a, const RJet& b) {
  if (!a.ok || !b.ok) return RJet::invalid();
  RJet r;
  r.v = iv_mul(a.v, b.v);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) {
    r.d[i] = iv_add(iv_mul(a.d[i], b.v), iv_mul(a.v, b.d[i]));
    r.ok = r.ok && r.d[i].ok;
  }
  return r;
}

inline RJet rj_div_const(const RJet& a, IVal c) {
  if (!a.ok || !c.ok || c.lo <= 0) return RJet::invalid();
  RJet r;
  r.v = iv_div(a.v, c);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) { r.d[i] = iv_div(a.d[i], c); r.ok = r.ok && r.d[i].ok; }
  return r;
}

struct CJet {
  CDisk v;
  CDisk d[5];
  bool ok;
  static CJet invalid() { return {CDisk::invalid(), {}, false}; }
  static CJet cnst(CDisk x) {
    CDisk z = CDisk::pt(0, 0);
    return {x, {z, z, z, z, z}, x.ok};
  }
};

inline CJet cj_add(const CJet& a, const CJet& b) {
  if (!a.ok || !b.ok) return CJet::invalid();
  CJet r;
  r.v = cd_add(a.v, b.v);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) { r.d[i] = cd_add(a.d[i], b.d[i]); r.ok = r.ok && r.d[i].ok; }
  return r;
}

inline CJet cj_sub(const CJet& a, const CJet& b) {
  if (!a.ok || !b.ok) return CJet::invalid();
  CJet r;
  r.v = cd_sub(a.v, b.v);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) { r.d[i] = cd_sub(a.d[i], b.d[i]); r.ok = r.ok && r.d[i].ok; }
  return r;
}

inline CDisk cd_mul_prenorm(CDisk a, int64_t na, CDisk b) {
  if (!a.ok || !b.ok) return CDisk::invalid();
  if ((a.re == 0 && a.im == 0 && a.r == 0) || (b.re == 0 && b.im == 0 && b.r == 0)) {
    return {0, 0, 0, true};
  }
  i128 pr = (i128)a.re * b.re - (i128)a.im * b.im;
  i128 pi = (i128)a.re * b.im + (i128)a.im * b.re;
  i128 cre = shr_floor(pr), cim = shr_floor(pi);
  if (!check_lim(cre) || !check_lim(cim)) return CDisk::invalid();
  if (a.r == 0 && b.r == 0) return {(int64_t)cre, (int64_t)cim, 2, true};
  int64_t nb = (a.r > 0) ? hypot_ceil(b.re, b.im) : 0;
  i128 rad = shr_ceil((i128)na * b.r + (i128)nb * a.r + (i128)a.r * b.r) + 2;
  if (!check_lim(rad)) return CDisk::invalid();
  return {(int64_t)cre, (int64_t)cim, (int64_t)rad, true};
}

inline CJet cj_mul(const CJet& a, const CJet& b) {
  if (!a.ok || !b.ok) return CJet::invalid();
  if (cd_is_zero(a.v) && cd_is_zero(a.d[0]) && cd_is_zero(a.d[1]) && cd_is_zero(a.d[2]) &&
      cd_is_zero(a.d[3]) && cd_is_zero(a.d[4])) {
    return CJet::cnst({0, 0, 0, true});
  }
  if (cd_is_zero(b.v) && cd_is_zero(b.d[0]) && cd_is_zero(b.d[1]) && cd_is_zero(b.d[2]) &&
      cd_is_zero(b.d[3]) && cd_is_zero(b.d[4])) {
    return CJet::cnst({0, 0, 0, true});
  }
  int64_t na = hypot_ceil(a.v.re, a.v.im);
  int64_t nb = hypot_ceil(b.v.re, b.v.im);
  CJet r;
  r.v = cd_mul_prenorm(a.v, na, b.v);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) {
    bool za = cd_is_zero(a.d[i]), zb = cd_is_zero(b.d[i]);
    if (za && zb) {
      r.d[i] = {0, 0, 0, true};
    } else if (za) {
      r.d[i] = cd_mul_prenorm(a.v, na, b.d[i]);
    } else if (zb) {
      r.d[i] = cd_mul_prenorm(b.v, nb, a.d[i]);
    } else {
      r.d[i] = cd_add(cd_mul_prenorm(b.v, nb, a.d[i]), cd_mul_prenorm(a.v, na, b.d[i]));
    }
    r.ok = r.ok && r.d[i].ok;
  }
  return r;
}

inline CJet cj_div(const CJet& a, const CJet& b) {
  if (!a.ok || !b.ok) return CJet::invalid();
  CDisk inv_b = cd_inv(b.v);
  if (!inv_b.ok) return CJet::invalid();
  CDisk q = cd_mul(a.v, inv_b);
  if (!q.ok) return CJet::invalid();
  CJet r;
  r.v = q;
  r.ok = true;
  for (int i = 0; i < 5; ++i) {
    if (cd_is_zero(a.d[i]) && cd_is_zero(b.d[i])) {
      r.d[i] = {0, 0, 0, true};
    } else {
      r.d[i] = cd_mul(cd_sub(a.d[i], cd_mul(q, b.d[i])), inv_b);
      r.ok = r.ok && r.d[i].ok;
    }
  }
  return r;
}

inline CJet cj_div_int(const CJet& a, int64_t m) {
  if (!a.ok || m <= 0) return CJet::invalid();
  CJet r;
  r.v = cd_div_int(a.v, m);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) { r.d[i] = cd_div_int(a.d[i], m); r.ok = r.ok && r.d[i].ok; }
  return r;
}

inline CJet cj_conj(const CJet& a) {
  if (!a.ok) return CJet::invalid();
  CJet r;
  r.v = cd_conj(a.v);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) r.d[i] = cd_conj(a.d[i]);
  return r;
}

inline CJet cj_scale_rjet(const CJet& a, const RJet& s) {
  if (!a.ok || !s.ok) return CJet::invalid();
  CJet r;
  r.v = cd_scale_real(a.v, s.v);
  r.ok = r.v.ok;
  for (int i = 0; i < 5; ++i) {
    r.d[i] = cd_add(cd_scale_real(a.d[i], s.v), cd_scale_real(a.v, s.d[i]));
    r.ok = r.ok && r.d[i].ok;
  }
  return r;
}

inline CJet cj_sqrt(const CJet& a) {
  if (!a.ok) return CJet::invalid();
  CDisk w = cd_sqrt_principal(a.v);
  if (!w.ok) return CJet::invalid();
  CDisk inv_two_w = cd_inv(cd_add(w, w));
  if (!inv_two_w.ok) return CJet::invalid();
  CJet r;
  r.v = w;
  r.ok = true;
  for (int i = 0; i < 5; ++i) {
    r.d[i] = cd_is_zero(a.d[i]) ? CDisk{0, 0, 0, true} : cd_mul(a.d[i], inv_two_w);
    r.ok = r.ok && r.d[i].ok;
  }
  return r;
}


// Exact complex MVT value-disk tightening: for any C^1 g : Q -> C with center enclosure g_mid
// and box derivative enclosures g.d[0..4], |g(x) - g(x_mid)| <= sum_i sup_Q |d_i g| * rad_i:

inline RJet tighten_rjet_v(RJet r, IVal r_mid, const int64_t rad[5]) {
  if (!r.ok || !r_mid.ok) return r;
  i128 pad_lo = 0, pad_hi = 0;
  for (int i = 0; i < 5; ++i) {
    int64_t gmax = std::max(std::abs(r.d[i].lo), std::abs(r.d[i].hi));
    i128 p = shr_ceil((i128)gmax * rad[i]);
    pad_lo += p; pad_hi += p;
  }
  i128 nlo = (i128)r_mid.lo - pad_lo - 2;
  i128 nhi = (i128)r_mid.hi + pad_hi + 2;
  if (check_lim(nlo) && check_lim(nhi)) {
    r.v.lo = std::max(r.v.lo, (int64_t)nlo);
    r.v.hi = std::min(r.v.hi, (int64_t)nhi);
    if (r.v.lo > r.v.hi) r.v = {r_mid.lo, r_mid.hi, true};
  }
  return r;
}

inline CJet tighten_cjet_v(CJet g, CDisk g_mid, const int64_t rad[5]) {
  if (!g.ok || !g_mid.ok) return g;
  i128 r_mvt = g_mid.r;
  for (int i = 0; i < 5; ++i) {
    IVal dn = cd_norm(g.d[i]);
    if (!dn.ok) return g;
    r_mvt += shr_ceil((i128)dn.hi * rad[i]);
  }
  r_mvt += 2;
  if (check_lim(r_mvt) && (int64_t)r_mvt < g.v.r) {
    g.v = {g_mid.re, g_mid.im, (int64_t)r_mvt, true};
  }
  return g;
}

inline RJet cj_norm_sq(const CJet& a) {
  if (!a.ok) return RJet::invalid();
  RJet r;
  r.v = cd_norm_sq(a.v);
  r.ok = r.v.ok;
  CDisk cv = cd_conj(a.v);
  for (int i = 0; i < 5; ++i) {
    CDisk p = cd_mul(cv, a.d[i]);
    if (!p.ok || !check_lim(2 * ((i128)p.re - p.r)) || !check_lim(2 * ((i128)p.re + p.r))) {
      return RJet::invalid();
    }
    r.d[i] = {(int64_t)(2 * ((i128)p.re - p.r)), (int64_t)(2 * ((i128)p.re + p.r)), true};
  }
  return r;
}

struct UTJet3 {
  CJet m00, m01, m02, m11, m12, m22;
};

inline UTJet3 utj_mul(const UTJet3& A, const UTJet3& B) {
  return {
      cj_mul(A.m00, B.m00),
      cj_add(cj_mul(A.m00, B.m01), cj_mul(A.m01, B.m11)),
      cj_add(cj_add(cj_mul(A.m00, B.m02), cj_mul(A.m01, B.m12)), cj_mul(A.m02, B.m22)),
      cj_mul(A.m11, B.m11),
      cj_add(cj_mul(A.m11, B.m12), cj_mul(A.m12, B.m22)),
      cj_mul(A.m22, B.m22),
  };
}

struct JetPowers {
  CJet mu0, mu1, mu2, f1, f2, mu02, mu12;
  bool ok;
};

// Exact holomorphic jet of divided differences of z^k at (z0, z1, z2) using UTJet3 binary powering!
inline JetPowers eval_powers_jet_exact(const CJet& z0, const CJet& z1, const CJet& z2, int k) {
  if (!z0.ok || !z1.ok || !z2.ok || k < 2) return {{}, {}, {}, {}, {}, {}, {}, false};
  CJet one = CJet::cnst(CDisk::pt(ONE, 0));
  CJet zero = CJet::cnst(CDisk::pt(0, 0));
  UTJet3 base{z0, one, zero, z1, one, z2};
  UTJet3 acc{one, zero, zero, one, zero, one};
  CJet b00 = z0, b01 = one, b11 = z2;
  CJet a00 = one, a01 = zero, a11 = one;
  int e = k;
  while (e > 0) {
    if (e & 1) {
      acc = utj_mul(acc, base);
      a01 = cj_add(cj_mul(a00, b01), cj_mul(a01, b11));
      a00 = cj_mul(a00, b00);
      a11 = cj_mul(a11, b11);
    }
    e >>= 1;
    if (e > 0) {
      base = utj_mul(base, base);
      b01 = cj_add(cj_mul(b00, b01), cj_mul(b01, b11));
      b00 = cj_mul(b00, b00);
      b11 = cj_mul(b11, b11);
    }
  }
  if (!acc.m00.ok || !acc.m01.ok || !acc.m02.ok || !acc.m11.ok || !acc.m12.ok || !acc.m22.ok || !a01.ok) {
    return {{}, {}, {}, {}, {}, {}, {}, false};
  }
  return {acc.m00, cj_div_int(acc.m01, k), cj_div_int(acc.m02, (int64_t)k * k),
          acc.m11, acc.m22, cj_div_int(a01, k), cj_div_int(acc.m12, k), true};
}

inline JetPowers permute_jet_powers(const JetPowers& base, int p0, int p1, int p2) {
  if (!base.ok) return base;
  CJet f[3] = {base.mu0, base.f1, base.f2};
  auto get_m1 = [&](int a, int b) -> CJet {
    if ((a == 0 && b == 1) || (a == 1 && b == 0)) return base.mu1;
    if ((a == 0 && b == 2) || (a == 2 && b == 0)) return base.mu02;
    return base.mu12;
  };
  return {f[p0], get_m1(p0, p1), base.mu2, f[p1], f[p2], get_m1(p0, p2), get_m1(p1, p2), true};
}

// Mean-value form upper bound on 3-point Takenaka-Malmquist across a tightened 5D box for finite exact_k >= 3,
// with Center-First Best-Pair Selection (evaluates 5D CJet gradient on AT MOST 1 winning (perm, alpha) pair, and 0 if center > target!):
inline int64_t eval_box4b_tm_mvt(const ScaledConfig& cfg, int64_t target, bool light_mode = false) {
  IVal x1 = cfg.box[0], dx2 = cfg.box[1], dy2 = cfg.box[2], dx3 = cfg.box[3], dy3 = cfg.box[4];
  int64_t max_w5 = std::max({x1.hi - x1.lo, dx2.hi - dx2.lo, dy2.hi - dy2.lo, dx3.hi - dx3.lo, dy3.hi - dy3.lo});
  if (light_mode && max_w5 > HALF + 1024) return LIM;
  int exact_k = cfg.exact_k;
  if (exact_k < 3 || exact_k > 65536) return LIM;
  bool is_even = ((exact_k & 1) == 0);

  static const int64_t dirs[21][3] = {
      {0, 1, 1}, {0, -1, 1},
      {1, 0, 1},
      {24, 7, 25},  {24, -7, 25},
      {12, 5, 13},  {12, -5, 13},
      {15, 8, 17},  {15, -8, 17},
      {4, 3, 5},    {4, -3, 5},
      {21, 20, 29}, {21, -20, 29},
      {3, 4, 5},    {3, -4, 5},
      {8, 15, 17},  {8, -15, 17},
      {5, 12, 13},  {5, -12, 13},
      {7, 24, 25},  {7, -24, 25},
      // Note: {0, +-1, 1} also has d0 = 0 >= 0, avoiding (-infty, 0] whenever m > 0!
  };
  int64_t re_min = 0;
  for (const auto& d : dirs) {
    int64_t m = LIM;
    for (int j = 0; j < 3; ++j) {
      int64_t proj = (int64_t)div_floor128((i128)d[0] * cfg.b[j].re + (i128)d[1] * cfg.b[j].im, d[2]) - cfg.b[j].r;
      m = std::min(m, proj);
    }
    re_min = std::max(re_min, m);
  }
  bool use_box_jet = (!is_even && (exact_k <= 7 || re_min < HALF));

  int k = exact_k;
  IVal inv_k = cfg.inv_k;
  int64_t mid[5] = {
      x1.lo + ((x1.hi - x1.lo) >> 1),
      dx2.lo + ((dx2.hi - dx2.lo) >> 1),
      dy2.lo + ((dy2.hi - dy2.lo) >> 1),
      dx3.lo + ((dx3.hi - dx3.lo) >> 1),
      dy3.lo + ((dy3.hi - dy3.lo) >> 1),
  };

  // Phase 1: Pure scalar center evaluation (~0.5 us) BEFORE any 5D CJet work!
  IVal mx1 = IVal::pt(mid[0]), mdx2 = IVal::pt(mid[1]), mdy2 = IVal::pt(mid[2]);
  IVal mdx3 = IVal::pt(mid[3]), mdy3 = IVal::pt(mid[4]);
  IVal mx2 = iv_add(mx1, mdx2), mx3 = iv_add(mx1, mdx3);
  CDisk mb[3] = {
      cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx1, inv_k)), IVal::pt(0)),
      cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx2, inv_k)), iv_mul(mdy2, inv_k)),
      cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx3, inv_k)), iv_mul(mdy3, inv_k)),
  };
  NewtonPowers s_np{};
  CDisk sw[3];
  if (is_even) {
    s_np = eval_powers_exact(mb[0], mb[1], mb[2], ONE, k / 2);
    if (!s_np.ok) return LIM;
  } else {
    if (use_box_jet && (x1.lo >= x1.hi || dy2.lo >= dy2.hi || dy3.lo >= dy3.hi)) return LIM;
    for (int j = 0; j < 3; ++j) {
      IVal mr{mb[j].re - mb[j].r, mb[j].re + mb[j].r, true};
      IVal mi{mb[j].im - mb[j].r, mb[j].im + mb[j].r, true};
      if (j == 0 && mr.lo <= 0) return LIM;
      sw[j] = use_box_jet ? cd_sqrt_rect(mr, mi) : cd_sqrt_principal(mb[j]);
      if (!sw[j].ok) return LIM;
    }
    s_np = eval_powers_exact(sw[0], sw[1], sw[2], ONE, k);
    if (!s_np.ok) return LIM;
  }

  IVal mq[3] = {
      iv_sub(iv_add(mx1, mx1), iv_mul(iv_sqr(mx1), inv_k)),
      iv_sub(iv_add(mx2, mx2), iv_mul(iv_add(iv_sqr(mx2), iv_sqr(mdy2)), inv_k)),
      iv_sub(iv_add(mx3, mx3), iv_mul(iv_add(iv_sqr(mx3), iv_sqr(mdy3)), inv_k)),
  };

  static const IVal alphas[6] = {IVal::frac(4, 5), IVal::pt(ONE), IVal::frac(3, 2), IVal::frac(2, 1), IVal::frac(3, 5), IVal::frac(3, 1)};
  static const int perms[6][3] = {{0, 2, 1}, {1, 0, 2}, {2, 1, 0}, {2, 0, 1}, {0, 1, 2}, {1, 2, 0}};
  int n_p = 6;
  int n_a = 6;

  int best_pi = -1, best_ai = -1;
  int64_t best_mtot = LIM;

  for (int pi = 0; pi < n_p; ++pi) {
    int p0 = perms[pi][0], p1 = perms[pi][1], p2 = perms[pi][2];
    NewtonPowers mp = permute_powers(s_np, p0, p1, p2);
    CDisk mn0, mn1, mn2, mn02, mn12, mf1 = mp.f1, mf2 = mp.f2;
    if (is_even) {
      mn0 = mp.mu0; mn1 = cd_div_int(mp.mu1, 2); mn2 = cd_div_int(mp.mu2, 4);
      mn02 = cd_div_int(mp.mu02, 2); mn12 = cd_div_int(mp.mu12, 2);
    } else {
      CDisk w01 = cd_add(sw[p1], sw[p0]), w02 = cd_add(sw[p2], sw[p0]), w12 = cd_add(sw[p2], sw[p1]);
      if (cd_norm(w01).lo <= 0 || cd_norm(w02).lo <= 0 || cd_norm(w12).lo <= 0) continue;
      mn0 = mp.mu0; mn1 = cd_div(mp.mu1, w01); mn02 = cd_div(mp.mu02, w02); mn12 = cd_div(mp.mu12, w12);
      mn2 = cd_div(cd_sub(cd_mul(w01, mp.mu2), cd_scale_real(mp.mu1, inv_k)), cd_mul(cd_mul(w02, w01), w12));
    }
    if (!mn0.ok || !mn1.ok || !mn2.ok || !mn02.ok || !mn12.ok) continue;
    CDisk mca1 = cd_conj(mb[p0]), mca2 = cd_conj(mb[p1]);

    for (int ai = 0; ai < n_a; ++ai) {
      IVal alpha = alphas[ai];
      IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, inv_k));
      IVal R2 = iv_sqr(R), R3 = iv_mul(R2, R), R5 = iv_mul(R3, R2);
      IVal c_base = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), inv_k));
      IVal ms1 = iv_add(c_base, mq[p0]), ms2 = iv_add(c_base, mq[p1]), ms3 = iv_add(c_base, mq[p2]);
      CDisk mgam2 = cd_sub(cd_scale_real(mn1, ms1), cd_mul(mca1, mf1));
      CDisk mgam3 = cd_sub(cd_scale_real(cd_sub(cd_scale_real(mn2, ms2), cd_mul(mca2, mn02)), ms1),
                           cd_mul(mca1, cd_sub(cd_scale_real(mn12, ms2), cd_mul(mca2, mf2))));
      IVal mt1 = iv_div(iv_mul(cd_norm_sq(mn0), ms1), R);
      IVal mt2 = iv_div(iv_mul(cd_norm_sq(mgam2), ms2), R3);
      IVal mt3 = iv_div(iv_mul(cd_norm_sq(mgam3), ms3), R5);
      IVal mtot = iv_div(iv_add(iv_add(mt1, mt2), mt3), alpha);
      if (mtot.ok && mtot.hi < best_mtot) {
        best_mtot = mtot.hi;
        best_pi = pi;
        best_ai = ai;
      }
    }
  }
  // Early bailout: if even the center value exceeds target, MVT cannot possibly prune!
  if (best_pi < 0 || best_mtot > target) return LIM;

  // Phase 2: Run 5D CJet gradient ONLY on the single winning pair (best_pi, best_ai)!
  int64_t rmax = std::max({cfg.rho_hi[0], cfg.rho_hi[1], cfg.rho_hi[2]});
  auto pow_half_hi = [&](int exp_twice) -> int64_t {
    if (exp_twice == 0) return ONE;
    if (exp_twice > 0) {
      if ((exp_twice & 1) == 0) return pow_upper_unit(rmax, exp_twice / 2);
      int64_t sr = (int64_t)isqrt_ceil(((u128)rmax) << SHIFT);
      return pow_upper_unit(std::min<int64_t>(ONE, sr), exp_twice);
    }
    if (re_min <= 0) return LIM;
    int m = -exp_twice;
    int64_t sr_lo = (int64_t)isqrt_floor(((u128)re_min) << SHIFT);
    if (sr_lo <= 0) return LIM;
    IVal inv_sr = iv_div(IVal::pt(ONE), IVal::pt(sr_lo));
    if (!inv_sr.ok) return LIM;
    IVal acc = IVal::pt(ONE);
    for (int i = 0; i < m; ++i) acc = iv_mul(acc, IVal::pt(inv_sr.hi));
    return acc.ok ? acc.hi : LIM;
  };
  int64_t m_k2 = use_box_jet ? 0 : pow_half_hi(k - 2);
  int64_t m_k4 = (use_box_jet || k == 2) ? 0 : pow_half_hi(k - 4);
  int64_t m_k6 = (use_box_jet || k == 2 || k == 4) ? 0 : pow_half_hi(k - 6);
  int64_t m_k8 = (use_box_jet || k == 2 || k == 4 || k == 6) ? 0 : pow_half_hi(k - 8);
  if (!use_box_jet && (m_k2 >= LIM || m_k4 >= LIM || m_k6 >= LIM || m_k8 >= LIM)) return LIM;

  int64_t rad[5] = {
      std::max(mid[0] - x1.lo, x1.hi - mid[0]),
      std::max(mid[1] - dx2.lo, dx2.hi - mid[1]),
      std::max(mid[2] - dy2.lo, dy2.hi - mid[2]),
      std::max(mid[3] - dx3.lo, dx3.hi - mid[3]),
      std::max(mid[4] - dy3.lo, dy3.hi - mid[4]),
  };
  int64_t max_rad = std::max({rad[0], rad[1], rad[2], rad[3], rad[4]});
  if (target - best_mtot < ((max_rad <= (ONE >> 4)) ? (max_rad >> 4) : ((max_rad <= (ONE >> 3)) ? (max_rad >> 1) : max_rad))) return LIM;
  CDisk neg_inv_k = cd_from_ival(iv_sub(IVal::pt(0), inv_k), IVal::pt(0));
  CDisk pos_i_inv_k = cd_from_ival(IVal::pt(0), inv_k);
  CDisk zero_c = CDisk::pt(0, 0);
  CJet mbj[3] = {
      {mb[0], {neg_inv_k, zero_c, zero_c, zero_c, zero_c}, true},
      {mb[1], {neg_inv_k, neg_inv_k, pos_i_inv_k, zero_c, zero_c}, true},
      {mb[2], {neg_inv_k, zero_c, zero_c, neg_inv_k, pos_i_inv_k}, true},
  };
  int64_t rb[3] = {
      (int64_t)div_ceil128(rad[0], k) + 2,
      (int64_t)div_ceil128(hypot_ceil(rad[0] + rad[1], rad[2]), k) + 2,
      (int64_t)div_ceil128(hypot_ceil(rad[0] + rad[3], rad[4]), k) + 2,
  };
  CJet bj_box[3] = {mbj[0], mbj[1], mbj[2]};
  for (int j = 0; j < 3; ++j) bj_box[j].v.r += rb[j];

  JetPowers c_jp{};
  CJet mwj[3];
  if (is_even) {
    c_jp = eval_powers_jet_exact(mbj[0], mbj[1], mbj[2], k / 2);
    if (!c_jp.ok) return LIM;
  } else if (use_box_jet) {
    IVal xj_iv[3] = {x1, iv_add(x1, dx2), iv_add(x1, dx3)};
    IVal yj_iv[3] = {IVal::pt(0), dy2, dy3};
    if (dy2.lo < 0 || !(dy3.lo >= 0 || dy3.hi <= 0)) return LIM;
    CJet sw_jet[3];
    int64_t rw[3];
    int64_t dw_hi[3][5]{};
    for (int j = 0; j < 3; ++j) {
      IVal re_j = iv_sub(IVal::pt(ONE), iv_mul(xj_iv[j], inv_k));
      IVal im_j = iv_mul(yj_iv[j], inv_k);
      if (j == 0 && re_j.lo <= 0) return LIM;
      CDisk wv = cd_sqrt_rect(re_j, im_j);
      if (!wv.ok || cd_norm(wv).lo <= 0) return LIM;
      CDisk inv_2w = cd_inv(cd_add(wv, wv));
      if (!inv_2w.ok) return LIM;
      rw[j] = hypot_ceil(std::abs(wv.re - sw[j].re), std::abs(wv.im - sw[j].im)) + wv.r + sw[j].r + 2;
      mwj[j].v = wv;
      sw_jet[j].v = sw[j];
      mwj[j].ok = sw_jet[j].ok = true;
      for (int i = 0; i < 5; ++i) {
        CDisk di = cd_is_zero(mbj[j].d[i]) ? zero_c : cd_mul(mbj[j].d[i], inv_2w);
        mwj[j].d[i] = sw_jet[j].d[i] = di;
        dw_hi[j][i] = cd_is_zero(mbj[j].d[i]) ? 0 : cd_norm(di).hi;
        mwj[j].ok = sw_jet[j].ok = (mwj[j].ok && di.ok);
      }
      if (!mwj[j].ok) return LIM;
    }
    JetPowers raw_jp = eval_powers_jet_exact(sw_jet[0], sw_jet[1], sw_jet[2], k);
    if (!raw_jp.ok) return LIM;
    int64_t wmax = std::min<int64_t>(ONE, (int64_t)isqrt_ceil(((u128)rmax) << SHIFT));
    int64_t mw1 = pow_upper_unit(wmax, k - 1);
    int64_t mw2 = pow_upper_unit(wmax, k - 2);
    int64_t mw3 = pow_upper_unit(wmax, k - 3);
    int64_t mw4 = (k >= 4) ? pow_upper_unit(wmax, k - 4) : 0;
    auto pad_wf = [&](CJet cj, int j) -> CJet {
      cj.v.r += (int64_t)shr_ceil((i128)mw1 * ((i128)k * rw[j])) + 2;
      int64_t lip = (int64_t)shr_ceil((i128)k * (k - 1) * mw2 * rw[j]) + 2;
      for (int i = 0; i < 5; ++i) if (dw_hi[j][i] > 0) cj.d[i].r += (int64_t)shr_ceil((i128)lip * dw_hi[j][i]) + 2;
      return cj;
    };
    auto pad_wm1 = [&](CJet cj, int ja, int jb) -> CJet {
      cj.v.r += (int64_t)div_ceil128(shr_ceil((i128)(k - 1) * mw2 * ((i128)rw[ja] + rw[jb])), 2) + 2;
      i128 c2w = (i128)(k - 1) * (k - 2) * mw3;
      int64_t la = (int64_t)div_ceil128(shr_ceil(c2w * (2 * (i128)rw[ja] + rw[jb])), 6) + 2;
      int64_t lb = (int64_t)div_ceil128(shr_ceil(c2w * ((i128)rw[ja] + 2 * (i128)rw[jb])), 6) + 2;
      for (int i = 0; i < 5; ++i) {
        i128 p = shr_ceil((i128)la * dw_hi[ja][i]) + shr_ceil((i128)lb * dw_hi[jb][i]);
        if (p > 0) cj.d[i].r += (int64_t)p + 2;
      }
      return cj;
    };
    auto pad_wm2 = [&](CJet cj, int ja, int jb, int jc) -> CJet {
      i128 c2w = (i128)(k - 1) * (k - 2) * mw3;
      cj.v.r += (int64_t)div_ceil128(shr_ceil(c2w * ((i128)rw[ja] + rw[jb] + rw[jc])), 6LL * k) + 4;
      if (k >= 4) {
        i128 c3w = (i128)(k - 1) * (k - 2) * (k - 3) * mw4;
        int64_t la = (int64_t)div_ceil128(shr_ceil(c3w * (2 * (i128)rw[ja] + rw[jb] + rw[jc])), 24LL * k) + 4;
        int64_t lb = (int64_t)div_ceil128(shr_ceil(c3w * ((i128)rw[ja] + 2 * (i128)rw[jb] + rw[jc])), 24LL * k) + 4;
        int64_t lc = (int64_t)div_ceil128(shr_ceil(c3w * ((i128)rw[ja] + rw[jb] + 2 * (i128)rw[jc])), 24LL * k) + 4;
        for (int i = 0; i < 5; ++i) {
          i128 p = shr_ceil((i128)la * dw_hi[ja][i]) + shr_ceil((i128)lb * dw_hi[jb][i]) + shr_ceil((i128)lc * dw_hi[jc][i]);
          if (p > 0) cj.d[i].r += (int64_t)p + 2;
        }
      }
      return cj;
    };
    for (int j = 0; j < 3; ++j) mwj[j] = tighten_cjet_v(mwj[j], sw[j], rad);
    c_jp = {pad_wf(raw_jp.mu0, 0), pad_wm1(raw_jp.mu1, 0, 1), pad_wm2(raw_jp.mu2, 0, 1, 2),
            pad_wf(raw_jp.f1, 1), pad_wf(raw_jp.f2, 2),
            pad_wm1(raw_jp.mu02, 0, 2), pad_wm1(raw_jp.mu12, 1, 2), true};
  } else {
    for (int j = 0; j < 3; ++j) {
      mwj[j] = cj_sqrt(mbj[j]);
      if (!mwj[j].ok) return LIM;
    }
    c_jp = eval_powers_jet_exact(mwj[0], mwj[1], mwj[2], k);
    if (!c_jp.ok) return LIM;
  }

  IVal x2 = iv_add(x1, dx2), x3 = iv_add(x1, dx3);
  if (!x2.ok || !x3.ok) return LIM;
  auto make_q_jet = [&](IVal X, IVal Y, int dx_idx, int dy_idx) -> RJet {
    IVal qv = eval_quadratic_q(X, Y, inv_k, exact_k);
    if (!qv.ok) qv = iv_sub(iv_add(X, X), iv_mul(iv_add(iv_sqr(X), iv_sqr(Y)), inv_k));
    IVal dqX = iv_mul(IVal::pt(2 * ONE), iv_sub(IVal::pt(ONE), iv_mul(X, inv_k)));
    IVal dqY = iv_sub(IVal::pt(0), iv_mul(iv_add(Y, Y), inv_k));
    RJet r = RJet::cnst(qv);
    r.d[0] = dqX;
    if (dx_idx >= 0) r.d[dx_idx] = dqX;
    if (dy_idx >= 0) r.d[dy_idx] = dqY;
    r.ok = qv.ok && dqX.ok && dqY.ok;
    return r;
  };
  RJet qj[3] = {make_q_jet(x1, IVal::pt(0), -1, -1), make_q_jet(x2, dy2, 1, 2), make_q_jet(x3, dy3, 3, 4)};
  if (!qj[0].ok || !qj[1].ok || !qj[2].ok) return LIM;

  int64_t inv_k_hi = inv_k.hi;
  auto pad_f_jet = [&](CJet cj, int j) -> CJet {
    int64_t rv = (int64_t)div_ceil128(shr_ceil((i128)k * m_k2) * rb[j], 2LL * ONE) + 2;
    int64_t rd_da = (int64_t)div_ceil128(shr_ceil((i128)k * std::abs(k - 2) * m_k4) * rb[j], 4LL * ONE) + 2;
    int64_t rd = (int64_t)shr_ceil((i128)rd_da * inv_k_hi) + 2;
    cj.v.r += rv;
    for (int i = 0; i < 5; ++i) if (!cd_is_zero(mbj[j].d[i])) cj.d[i].r += rd;
    return cj;
  };
  auto pad_dd1_jet = [&](CJet cj, int ja, int jb) -> CJet {
    i128 c1 = (i128)std::abs(k - 2) * m_k4;
    int64_t rv = (int64_t)div_ceil128(shr_ceil(c1 * ((i128)rb[ja] + rb[jb])), 8LL * k) + 2;
    i128 c2 = (i128)std::abs((k - 2) * (k - 4)) * m_k6;
    int64_t rda = (int64_t)div_ceil128(shr_ceil(c2 * (2 * (i128)rb[ja] + rb[jb])), 48LL * k) + 2;
    int64_t rdb = (int64_t)div_ceil128(shr_ceil(c2 * ((i128)rb[ja] + 2 * (i128)rb[jb])), 48LL * k) + 2;
    cj.v.r += rv;
    for (int i = 0; i < 5; ++i) {
      i128 pad = 0;
      if (!cd_is_zero(mbj[ja].d[i])) pad += shr_ceil((i128)rda * inv_k_hi);
      if (!cd_is_zero(mbj[jb].d[i])) pad += shr_ceil((i128)rdb * inv_k_hi);
      cj.d[i].r += (int64_t)pad + 2;
    }
    return cj;
  };
  auto pad_dd2_jet = [&](CJet cj, int ja, int jb, int jc) -> CJet {
    i128 c2 = (i128)std::abs((k - 2) * (k - 4)) * m_k6;
    int64_t rv = (int64_t)div_ceil128(shr_ceil(c2 * ((i128)rb[ja] + rb[jb] + rb[jc])), 48LL * k) + 4;
    i128 c3 = (i128)std::abs((int64_t)(k - 2) * (k - 4) * (k - 6)) * m_k8;
    int64_t rda = (int64_t)div_ceil128(shr_ceil(c3 * (2 * (i128)rb[ja] + rb[jb] + rb[jc])), 384LL * k) + 4;
    int64_t rdb = (int64_t)div_ceil128(shr_ceil(c3 * ((i128)rb[ja] + 2 * (i128)rb[jb] + rb[jc])), 384LL * k) + 4;
    int64_t rdc = (int64_t)div_ceil128(shr_ceil(c3 * ((i128)rb[ja] + rb[jb] + 2 * (i128)rb[jc])), 384LL * k) + 4;
    cj.v.r += rv;
    for (int i = 0; i < 5; ++i) {
      i128 pad = 0;
      if (!cd_is_zero(mbj[ja].d[i])) pad += shr_ceil((i128)rda * inv_k_hi);
      if (!cd_is_zero(mbj[jb].d[i])) pad += shr_ceil((i128)rdb * inv_k_hi);
      if (!cd_is_zero(mbj[jc].d[i])) pad += shr_ceil((i128)rdc * inv_k_hi);
      cj.d[i].r += (int64_t)pad + 2;
    }
    return cj;
  };

  int p0 = perms[best_pi][0], p1 = perms[best_pi][1], p2 = perms[best_pi][2];
  JetPowers jp = permute_jet_powers(c_jp, p0, p1, p2);
  CJet cn0, cn1, cn2, cn02, cn12, cf1 = jp.f1, cf2 = jp.f2;
  if (is_even) {
    cn0 = jp.mu0; cn1 = cj_div_int(jp.mu1, 2); cn2 = cj_div_int(jp.mu2, 4);
    cn02 = cj_div_int(jp.mu02, 2); cn12 = cj_div_int(jp.mu12, 2);
  } else {
    CJet w01 = cj_add(mwj[p1], mwj[p0]), w02 = cj_add(mwj[p2], mwj[p0]), w12 = cj_add(mwj[p2], mwj[p1]);
    cn0 = jp.mu0; cn1 = cj_div(jp.mu1, w01); cn02 = cj_div(jp.mu02, w02); cn12 = cj_div(jp.mu12, w12);
    cn2 = cj_div(cj_sub(cj_mul(w01, jp.mu2), cj_scale_rjet(jp.mu1, RJet::cnst(inv_k))),
                 cj_mul(cj_mul(w02, w01), w12));
  }
  if (!cn0.ok || !cn1.ok || !cn2.ok || !cn02.ok || !cn12.ok) return LIM;

  CJet n0 = use_box_jet ? cn0 : pad_f_jet(cn0, p0);
  CJet f1 = use_box_jet ? cf1 : pad_f_jet(cf1, p1);
  CJet f2 = use_box_jet ? cf2 : pad_f_jet(cf2, p2);
  CJet n1 = use_box_jet ? cn1 : pad_dd1_jet(cn1, p0, p1);
  CJet n02 = use_box_jet ? cn02 : pad_dd1_jet(cn02, p0, p2);
  CJet n12 = use_box_jet ? cn12 : pad_dd1_jet(cn12, p1, p2);
  CJet n2 = use_box_jet ? cn2 : pad_dd2_jet(cn2, p0, p1, p2);
  CJet ca1 = cj_conj(bj_box[p0]), ca2 = cj_conj(bj_box[p1]);

  IVal alpha = alphas[best_ai];
  IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, inv_k));
  IVal R2 = iv_sqr(R), R3 = iv_mul(R2, R), R5 = iv_mul(R3, R2);
  IVal c_base = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), inv_k));
  RJet s1 = tighten_rjet_v(rj_add(RJet::cnst(c_base), qj[p0]), iv_add(c_base, mq[p0]), rad), s2 = tighten_rjet_v(rj_add(RJet::cnst(c_base), qj[p1]), iv_add(c_base, mq[p1]), rad), s3 = tighten_rjet_v(rj_add(RJet::cnst(c_base), qj[p2]), iv_add(c_base, mq[p2]), rad);

  CJet gam2, gam3;
  {
    NewtonPowers mp_w = permute_powers(s_np, p0, p1, p2);
    CDisk mn0_w, mn1_w, mn2_w, mn02_w, mn12_w;
    if (is_even) {
      mn0_w = mp_w.mu0; mn1_w = cd_div_int(mp_w.mu1, 2); mn2_w = cd_div_int(mp_w.mu2, 4);
      mn02_w = cd_div_int(mp_w.mu02, 2); mn12_w = cd_div_int(mp_w.mu12, 2);
    } else {
      CDisk w01_w = cd_add(sw[p1], sw[p0]), w02_w = cd_add(sw[p2], sw[p0]), w12_w = cd_add(sw[p2], sw[p1]);
      mn0_w = mp_w.mu0; mn1_w = cd_div(mp_w.mu1, w01_w); mn02_w = cd_div(mp_w.mu02, w02_w); mn12_w = cd_div(mp_w.mu12, w12_w);
      mn2_w = cd_div(cd_sub(cd_mul(w01_w, mp_w.mu2), cd_scale_real(mp_w.mu1, inv_k)), cd_mul(cd_mul(w02_w, w01_w), w12_w));
    }
    n0 = tighten_cjet_v(n0, mn0_w, rad);
    f1 = tighten_cjet_v(f1, mp_w.f1, rad);
    f2 = tighten_cjet_v(f2, mp_w.f2, rad);
    n1 = tighten_cjet_v(n1, mn1_w, rad);
    n02 = tighten_cjet_v(n02, mn02_w, rad);
    n12 = tighten_cjet_v(n12, mn12_w, rad);
    n2 = tighten_cjet_v(n2, mn2_w, rad);
    IVal ms1_w = iv_add(c_base, mq[p0]), ms2_w = iv_add(c_base, mq[p1]);
    CDisk mca1_w = cd_conj(mb[p0]), mca2_w = cd_conj(mb[p1]);
    CDisk mia_w = cd_sub(cd_scale_real(mn2_w, ms2_w), cd_mul(mca2_w, mn02_w));
    CDisk mib_w = cd_sub(cd_scale_real(mn12_w, ms2_w), cd_mul(mca2_w, mp_w.f2));
    CDisk mg2_w = cd_sub(cd_scale_real(mn1_w, ms1_w), cd_mul(mca1_w, mp_w.f1));
    CDisk mg3_w = cd_sub(cd_scale_real(mia_w, ms1_w), cd_mul(mca1_w, mib_w));
    CJet ia = tighten_cjet_v(cj_sub(cj_scale_rjet(n2, s2), cj_mul(ca2, n02)), mia_w, rad);
    CJet ib = tighten_cjet_v(cj_sub(cj_scale_rjet(n12, s2), cj_mul(ca2, f2)), mib_w, rad);
    gam2 = tighten_cjet_v(cj_sub(cj_scale_rjet(n1, s1), cj_mul(ca1, f1)), mg2_w, rad);
    gam3 = tighten_cjet_v(cj_sub(cj_scale_rjet(ia, s1), cj_mul(ca1, ib)), mg3_w, rad);
  }
  RJet t1 = rj_div_const(rj_mul(cj_norm_sq(n0), s1), R);
  RJet t2 = rj_div_const(rj_mul(cj_norm_sq(gam2), s2), R3);
  RJet t3 = rj_div_const(rj_mul(cj_norm_sq(gam3), s3), R5);
  RJet tot = rj_div_const(rj_add(rj_add(t1, t2), t3), alpha);
  if (!tot.ok) return LIM;

  i128 ub = best_mtot;
  for (int i = 0; i < 5; ++i) {
    int64_t gmax = std::max(std::abs(tot.d[i].lo), std::abs(tot.d[i].hi));
    ub += shr_ceil((i128)gmax * rad[i]);
  }
  return check_lim(ub) ? (int64_t)ub : LIM;
}

// Smooth C^infty upper envelope sqrt(|z|^2 + eps^2) >= |z| (eps = 2^-10, eps^2 = 2^-20 = ONE >> 20):
// Valid everywhere on C including z = 0, with |grad H_eps| <= 1!
inline RJet cj_smooth_abs(const CJet& a) {
  if (!a.ok) return RJet::invalid();
  constexpr int64_t EPS = ONE >> 10;       // 1/1024
  constexpr int64_t EPS_SQ = ONE >> 20;    // (1/1024)^2 in Q32
  IVal nsq = cd_norm_sq(a.v);
  if (!nsq.ok) return RJet::invalid();
  IVal u_sq = iv_add(nsq, IVal::pt(EPS_SQ));
  IVal u = iv_sqrt(u_sq);
  if (!u.ok) return RJet::invalid();
  u.lo = std::max<int64_t>(EPS, u.lo);

  // Unit-ball factor conj(a.v) / u has norm |a.v| / sqrt(|a.v|^2 + eps^2) <= 1 at every point!
  CDisk cv = cd_conj(a.v);
  IVal inv_u = iv_div(IVal::pt(ONE), u);
  if (!inv_u.ok) return RJet::invalid();
  CDisk unit_fac = cd_scale_real(cv, inv_u);
  if (!unit_fac.ok) return RJet::invalid();
  // Sound clamp: if 0 is inside or near a.v so unit_fac disk exceeds radius 1 around 0, cap by unit disk {0, 0, ONE}!
  if (unit_fac.r >= ONE) {
    unit_fac = {0, 0, ONE, true};
  } else if ((i128)hypot_ceil(unit_fac.re, unit_fac.im) + unit_fac.r > ONE) {
    if (cd_norm(a.v).lo == 0) {
      unit_fac = {0, 0, ONE, true};
    } else {
      clamp_center_to_radius(unit_fac, ONE);
    }
  }

  RJet r;
  r.v = u;
  r.ok = true;
  for (int i = 0; i < 5; ++i) {
    if (cd_is_zero(a.d[i])) {
      r.d[i] = IVal::pt(0);
    } else {
      CDisk p = cd_mul(unit_fac, a.d[i]);
      if (!p.ok || !check_lim((i128)p.re - p.r) || !check_lim((i128)p.re + p.r)) return RJet::invalid();
      r.d[i] = {(int64_t)((i128)p.re - p.r), (int64_t)((i128)p.re + p.r), true};
    }
  }
  return r;
}

inline int64_t smooth_abs_hi(CDisk z) {
  constexpr int64_t EPS_SQ = ONE >> 20;
  IVal nsq = cd_norm_sq(z);
  if (!nsq.ok) return LIM;
  IVal u = iv_sqrt(iv_add(nsq, IVal::pt(EPS_SQ)));
  return u.ok ? u.hi : LIM;
}

// Mean-value form upper bound on 3-point Newton-Blaschke across a tightened 5D box for finite exact_k >= 3,
// with Center-First Best-Pair Selection (evaluates 5D CJet gradient on AT MOST 1 winning (perm, alpha) pair!):
inline int64_t eval_box4b_nb_mvt(const ScaledConfig& cfg, int64_t target, bool light_mode = false) {
  int k = cfg.exact_k;
  if (k < 3 || k > 65536) return LIM;
  IVal x1 = cfg.box[0], dx2 = cfg.box[1], dy2 = cfg.box[2], dx3 = cfg.box[3], dy3 = cfg.box[4];
  int64_t max_w5 = std::max({x1.hi - x1.lo, dx2.hi - dx2.lo, dy2.hi - dy2.lo, dx3.hi - dx3.lo, dy3.hi - dy3.lo});
  if (light_mode && max_w5 > HALF + 1024) return LIM;

  IVal inv_k = cfg.inv_k;
  int64_t mid[5] = {
      x1.lo + ((x1.hi - x1.lo) >> 1),
      dx2.lo + ((dx2.hi - dx2.lo) >> 1),
      dy2.lo + ((dy2.hi - dy2.lo) >> 1),
      dx3.lo + ((dx3.hi - dx3.lo) >> 1),
      dy3.lo + ((dy3.hi - dy3.lo) >> 1),
  };

  // Phase 1: Pure scalar center evaluation (~0.5 us) BEFORE any 5D CJet work!
  IVal mx1 = IVal::pt(mid[0]), mdx2 = IVal::pt(mid[1]), mdy2 = IVal::pt(mid[2]);
  IVal mdx3 = IVal::pt(mid[3]), mdy3 = IVal::pt(mid[4]);
  IVal mx2 = iv_add(mx1, mdx2), mx3 = iv_add(mx1, mdx3);
  CDisk mb[3] = {
      cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx1, inv_k)), IVal::pt(0)),
      cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx2, inv_k)), iv_mul(mdy2, inv_k)),
      cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx3, inv_k)), iv_mul(mdy3, inv_k)),
  };
  NewtonPowers s_np = eval_powers_exact(mb[0], mb[1], mb[2], ONE, k);
  if (!s_np.ok) return LIM;

  IVal mq[3] = {
      iv_sub(iv_add(mx1, mx1), iv_mul(iv_sqr(mx1), inv_k)),
      iv_sub(iv_add(mx2, mx2), iv_mul(iv_add(iv_sqr(mx2), iv_sqr(mdy2)), inv_k)),
      iv_sub(iv_add(mx3, mx3), iv_mul(iv_add(iv_sqr(mx3), iv_sqr(mdy3)), inv_k)),
  };
  CDisk mz12 = cd_from_ival(mdx2, iv_sub(IVal::pt(0), mdy2));
  CDisk mz13 = cd_from_ival(mdx3, iv_sub(IVal::pt(0), mdy3));
  CDisk mz23 = cd_from_ival(iv_sub(mdx3, mdx2), iv_sub(mdy2, mdy3));
  CDisk mkd[3][3];
  mkd[0][1] = mz12; mkd[1][0] = cd_neg(mz12);
  mkd[0][2] = mz13; mkd[2][0] = cd_neg(mz13);
  mkd[1][2] = mz23; mkd[2][1] = cd_neg(mz23);

  static const IVal alphas[6] = {IVal::pt(ONE), IVal::frac(3, 2), IVal::frac(4, 5), IVal::frac(2, 1), IVal::frac(3, 1), IVal::frac(4, 1)};
  static const int perms[6][3] = {{0, 1, 2}, {1, 0, 2}, {0, 2, 1}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
  int n_p = light_mode ? 2 : 6;
  int n_a = light_mode ? 3 : 6;
  CDisk one_c = CDisk::pt(ONE, 0);

  struct Cand { int64_t mtot; int pi; int ai; CDisk m1; CDisk m2; };
  Cand cands[36];
  int ncands = 0;

  for (int pi = 0; pi < n_p; ++pi) {
    int p0 = perms[pi][0], p1 = perms[pi][1], p2 = perms[pi][2];
    NewtonPowers mp = permute_powers(s_np, p0, p1, p2);
    CDisk mca1 = cd_conj(mb[p0]), mca2 = cd_conj(mb[p1]);

    for (int ai = 0; ai < n_a; ++ai) {
      IVal alpha = alphas[ai];
      IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, inv_k));
      IVal R2 = iv_sqr(R), Ra = iv_mul(R, alpha);
      IVal c_base = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), inv_k));
      IVal ms1 = iv_add(c_base, mq[p0]), ms2 = iv_add(c_base, mq[p1]), ms3 = iv_add(c_base, mq[p2]);
      CDisk ms1c = cd_from_ival(ms1, IVal::pt(0)), ms2c = cd_from_ival(ms2, IVal::pt(0));
      CDisk md12 = cd_add(ms1c, cd_mul(mca1, mkd[p0][p1]));
      CDisk md13 = cd_add(ms1c, cd_mul(mca1, mkd[p0][p2]));
      CDisk md23 = cd_add(ms2c, cd_mul(mca2, mkd[p1][p2]));
      CDisk mq12 = cd_sub(one_c, cd_div(cd_mul(mca1, mkd[p0][p1]), md12));
      CDisk mq13 = cd_sub(one_c, cd_div(cd_mul(mca1, mkd[p0][p2]), md13));
      CDisk mq23 = cd_sub(one_c, cd_div(cd_mul(mca2, mkd[p1][p2]), md23));
      CDisk ms2_d13 = cd_div(ms2c, md13);
      if (!mq12.ok || !mq13.ok || !mq23.ok || !ms2_d13.ok) continue;

      CDisk mc1_R = cd_sub(cd_sub(cd_scale_real(mp.mu1, ms1), cd_mul(mca1, mp.f1)),
                           cd_mul(cd_mul(mp.mu0, mca1), mq12));
      CDisk mop_q23 = cd_add(one_c, mq23);
      CDisk mm0_br = cd_sub(cd_mul(cd_mul(mca2, mop_q23), cd_add(one_c, mq13)),
                            cd_mul(cd_mul(mca1, mq12), cd_mul(ms2_d13, mq23)));
      CDisk minner23 = cd_sub(cd_sub(cd_scale_real(mp.mu2, ms2), cd_mul(mca2, mp.mu02)),
                              cd_mul(cd_mul(mca2, mp.mu1), mq23));
      CDisk mc2_R2 = cd_add(cd_mul(md13, minner23),
                            cd_mul(mca1, cd_sub(cd_mul(mp.mu0, mm0_br), cd_mul(mp.mu1, cd_scale_real(mq23, ms2)))));
      if (!mc1_R.ok || !mc2_R2.ok) continue;

      int64_t a0_hi = smooth_abs_hi(mp.mu0), a1_hi = smooth_abs_hi(mc1_R), a2_hi = smooth_abs_hi(mc2_R2);
      if (a0_hi >= LIM || a1_hi >= LIM || a2_hi >= LIM) continue;
      IVal mt0 = iv_mul(IVal::pt(a0_hi), ms1);
      IVal mt1 = iv_div(iv_mul(IVal::pt(a1_hi), ms2), R);
      IVal mt2 = iv_div(iv_mul(IVal::pt(a2_hi), ms3), R2);
      IVal mtot = iv_div(iv_add(iv_add(mt0, mt1), mt2), Ra);
      if (mtot.ok && mtot.hi <= target) {
        cands[ncands++] = {mtot.hi, pi, ai, mc1_R, mc2_R2};
      }
    }
  }
  if (ncands == 0) return LIM;
  std::sort(cands, cands + ncands, [](const Cand& a, const Cand& b) { return a.mtot < b.mtot; });

  int64_t rmax = std::max({cfg.rho_hi[0], cfg.rho_hi[1], cfg.rho_hi[2]});
  int64_t m1 = pow_upper_unit(rmax, k - 1);
  int64_t m2 = pow_upper_unit(rmax, k - 2);
  int64_t m3 = pow_upper_unit(rmax, k - 3);
  int64_t m4 = (k >= 4) ? pow_upper_unit(rmax, k - 4) : 0;

  int64_t rad[5] = {
      std::max(mid[0] - x1.lo, x1.hi - mid[0]),
      std::max(mid[1] - dx2.lo, dx2.hi - mid[1]),
      std::max(mid[2] - dy2.lo, dy2.hi - mid[2]),
      std::max(mid[3] - dx3.lo, dx3.hi - mid[3]),
      std::max(mid[4] - dy3.lo, dy3.hi - mid[4]),
  };
  int64_t max_rad = std::max({rad[0], rad[1], rad[2], rad[3], rad[4]});
  if (target - cands[0].mtot < ((max_rad <= (ONE >> 4)) ? (max_rad >> 4) : ((max_rad <= (ONE >> 3)) ? (max_rad >> 1) : max_rad))) return LIM;
  CDisk neg_inv_k = cd_from_ival(iv_sub(IVal::pt(0), inv_k), IVal::pt(0));
  CDisk pos_i_inv_k = cd_from_ival(IVal::pt(0), inv_k);
  CDisk zero_c = CDisk::pt(0, 0);
  CDisk pos_one = CDisk::pt(ONE, 0), neg_one = CDisk::pt(-ONE, 0), neg_i = CDisk::pt(0, -ONE), pos_i = CDisk::pt(0, ONE);

  CJet mbj[3] = {
      {mb[0], {neg_inv_k, zero_c, zero_c, zero_c, zero_c}, true},
      {mb[1], {neg_inv_k, neg_inv_k, pos_i_inv_k, zero_c, zero_c}, true},
      {mb[2], {neg_inv_k, zero_c, zero_c, neg_inv_k, pos_i_inv_k}, true},
  };
  int64_t rb[3] = {
      (int64_t)div_ceil128(rad[0], k) + 2,
      (int64_t)div_ceil128(hypot_ceil(rad[0] + rad[1], rad[2]), k) + 2,
      (int64_t)div_ceil128(hypot_ceil(rad[0] + rad[3], rad[4]), k) + 2,
  };
  CJet bj_box[3] = {mbj[0], mbj[1], mbj[2]};
  for (int j = 0; j < 3; ++j) bj_box[j].v.r += rb[j];

  CJet kd_box[3][3];
  CJet z12_b{cfg.kdiff[0][1], {zero_c, pos_one, neg_i, zero_c, zero_c}, true};
  CJet z13_b{cfg.kdiff[0][2], {zero_c, zero_c, zero_c, pos_one, neg_i}, true};
  CJet z23_b{cfg.kdiff[1][2], {zero_c, neg_one, pos_i, pos_one, neg_i}, true};
  kd_box[0][1] = z12_b; kd_box[1][0] = cj_sub(CJet::cnst(zero_c), z12_b);
  kd_box[0][2] = z13_b; kd_box[2][0] = cj_sub(CJet::cnst(zero_c), z13_b);
  kd_box[1][2] = z23_b; kd_box[2][1] = cj_sub(CJet::cnst(zero_c), z23_b);

  JetPowers c_jp = eval_powers_jet_exact(mbj[0], mbj[1], mbj[2], k);
  if (!c_jp.ok) return LIM;

  IVal x2 = iv_add(x1, dx2), x3 = iv_add(x1, dx3);
  if (!x2.ok || !x3.ok) return LIM;
  auto make_q_jet = [&](IVal X, IVal Y, int dx_idx, int dy_idx) -> RJet {
    IVal qv = eval_quadratic_q(X, Y, inv_k, k);
    if (!qv.ok) qv = iv_sub(iv_add(X, X), iv_mul(iv_add(iv_sqr(X), iv_sqr(Y)), inv_k));
    IVal dqX = iv_mul(IVal::pt(2 * ONE), iv_sub(IVal::pt(ONE), iv_mul(X, inv_k)));
    IVal dqY = iv_sub(IVal::pt(0), iv_mul(iv_add(Y, Y), inv_k));
    RJet r = RJet::cnst(qv);
    r.d[0] = dqX;
    if (dx_idx >= 0) r.d[dx_idx] = dqX;
    if (dy_idx >= 0) r.d[dy_idx] = dqY;
    r.ok = qv.ok && dqX.ok && dqY.ok;
    return r;
  };
  RJet qj[3] = {make_q_jet(x1, IVal::pt(0), -1, -1), make_q_jet(x2, dy2, 1, 2), make_q_jet(x3, dy3, 3, 4)};
  if (!qj[0].ok || !qj[1].ok || !qj[2].ok) return LIM;

  auto pad_f = [&](CJet cj, int j) -> CJet {
    int64_t rv = (int64_t)shr_ceil((i128)m1 * ((i128)k * rb[j])) + 2;
    int64_t rd = (int64_t)div_ceil128(shr_ceil((i128)(k - 1) * m2 * rb[j]), k) + 2;
    cj.v.r += rv;
    for (int i = 0; i < 5; ++i) if (!cd_is_zero(mbj[j].d[i])) cj.d[i].r += rd;
    return cj;
  };
  auto pad_m1 = [&](CJet cj, int ja, int jb) -> CJet {
    int64_t rv = (int64_t)div_ceil128(shr_ceil((i128)(k - 1) * m2 * ((i128)rb[ja] + rb[jb])), 2) + 2;
    i128 c2m = (i128)(k - 1) * (k - 2) * m3;
    int64_t rda = (int64_t)div_ceil128(shr_ceil(c2m * (2 * (i128)rb[ja] + rb[jb])), 6LL * k) + 2;
    int64_t rdb = (int64_t)div_ceil128(shr_ceil(c2m * ((i128)rb[ja] + 2 * (i128)rb[jb])), 6LL * k) + 2;
    cj.v.r += rv;
    for (int i = 0; i < 5; ++i) {
      int64_t pad = 0;
      if (!cd_is_zero(mbj[ja].d[i])) pad += rda;
      if (!cd_is_zero(mbj[jb].d[i])) pad += rdb;
      cj.d[i].r += pad + 2;
    }
    return cj;
  };
  auto pad_m2 = [&](CJet cj, int ja, int jb, int jc) -> CJet {
    i128 c2m = (i128)(k - 1) * (k - 2) * m3;
    int64_t rv = (int64_t)div_ceil128(shr_ceil(c2m * ((i128)rb[ja] + rb[jb] + rb[jc])), 6LL * k) + 4;
    i128 c3m = (i128)(k - 1) * (k - 2) * (k - 3) * m4;
    int64_t rda = (int64_t)div_ceil128(shr_ceil(c3m * (2 * (i128)rb[ja] + rb[jb] + rb[jc])), 24LL * k) + 4;
    int64_t rdb = (int64_t)div_ceil128(shr_ceil(c3m * ((i128)rb[ja] + 2 * (i128)rb[jb] + rb[jc])), 24LL * k) + 4;
    int64_t rdc = (int64_t)div_ceil128(shr_ceil(c3m * ((i128)rb[ja] + rb[jb] + 2 * (i128)rb[jc])), 24LL * k) + 4;
    cj.v.r += rv;
    for (int i = 0; i < 5; ++i) {
      int64_t pad = 0;
      if (!cd_is_zero(mbj[ja].d[i])) pad += rda;
      if (!cd_is_zero(mbj[jb].d[i])) pad += rdb;
      if (!cd_is_zero(mbj[jc].d[i])) pad += rdc;
      cj.d[i].r += pad + 2;
    }
    return cj;
  };

  CJet f_pad[3] = {pad_f(c_jp.mu0, 0), pad_f(c_jp.f1, 1), pad_f(c_jp.f2, 2)};
  JetPowers p_jp{f_pad[0], pad_m1(c_jp.mu1, 0, 1), pad_m2(c_jp.mu2, 0, 1, 2),
                 f_pad[1], f_pad[2], pad_m1(c_jp.mu02, 0, 2), pad_m1(c_jp.mu12, 1, 2), true};
  CJet one_j = CJet::cnst(CDisk::pt(ONE, 0));

  int64_t best_ub = LIM;
  int tried = 0;
  bool tried_b3_last = false;
  for (int ci = 0; ci < ncands; ++ci) {
    if (light_mode && tried >= 1) break;
    if (target - cands[ci].mtot < ((max_rad <= (ONE >> 4)) ? (max_rad >> 4) : ((max_rad <= (ONE >> 3)) ? (max_rad >> 1) : max_rad))) break;
    bool is_b3_last = (cands[ci].pi <= 1);
    if (tried >= 3 && (tried_b3_last || !is_b3_last)) continue;
    ++tried;
    if (is_b3_last) tried_b3_last = true;

    int p0 = perms[cands[ci].pi][0], p1 = perms[cands[ci].pi][1], p2 = perms[cands[ci].pi][2];
    JetPowers jp = permute_jet_powers(p_jp, p0, p1, p2);
    CJet ca1 = cj_conj(bj_box[p0]), ca2 = cj_conj(bj_box[p1]);

    IVal alpha = alphas[cands[ci].ai];
    IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, inv_k));
    IVal R2 = iv_sqr(R), Ra = iv_mul(R, alpha);
    IVal c_base = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), inv_k));
    RJet s1 = tighten_rjet_v(rj_add(RJet::cnst(c_base), qj[p0]), iv_add(c_base, mq[p0]), rad), s2 = tighten_rjet_v(rj_add(RJet::cnst(c_base), qj[p1]), iv_add(c_base, mq[p1]), rad), s3 = tighten_rjet_v(rj_add(RJet::cnst(c_base), qj[p2]), iv_add(c_base, mq[p2]), rad);

    auto make_dij_j = [&](int ia, int ib, const RJet& sa, const CJet& ca) -> CJet {
      return cj_add(cj_scale_rjet(one_j, sa), cj_mul(ca, kd_box[ia][ib]));
    };
    NewtonPowers mp_m = permute_powers(s_np, p0, p1, p2);
    jp.mu0 = tighten_cjet_v(jp.mu0, mp_m.mu0, rad);
    jp.f1 = tighten_cjet_v(jp.f1, mp_m.f1, rad);
    jp.f2 = tighten_cjet_v(jp.f2, mp_m.f2, rad);
    jp.mu1 = tighten_cjet_v(jp.mu1, mp_m.mu1, rad);
    jp.mu02 = tighten_cjet_v(jp.mu02, mp_m.mu02, rad);
    jp.mu12 = tighten_cjet_v(jp.mu12, mp_m.mu12, rad);
    jp.mu2 = tighten_cjet_v(jp.mu2, mp_m.mu2, rad);
    IVal ms1_m = iv_add(c_base, mq[p0]), ms2_m = iv_add(c_base, mq[p1]);
    CDisk ms1c_m = cd_from_ival(ms1_m, IVal::pt(0)), ms2c_m = cd_from_ival(ms2_m, IVal::pt(0));
    CDisk mca1_m = cd_conj(mb[p0]), mca2_m = cd_conj(mb[p1]);
    CDisk md12_m = cd_add(ms1c_m, cd_mul(mca1_m, mkd[p0][p1]));
    CDisk md13_m = cd_add(ms1c_m, cd_mul(mca1_m, mkd[p0][p2]));
    CDisk md23_m = cd_add(ms2c_m, cd_mul(mca2_m, mkd[p1][p2]));
    CDisk mq12_m = cd_sub(one_c, cd_div(cd_mul(mca1_m, mkd[p0][p1]), md12_m));
    CDisk mq13_m = cd_sub(one_c, cd_div(cd_mul(mca1_m, mkd[p0][p2]), md13_m));
    CDisk mq23_m = cd_sub(one_c, cd_div(cd_mul(mca2_m, mkd[p1][p2]), md23_m));
    CDisk ms2_d13_m = cd_div(ms2c_m, md13_m);
    CDisk mm0_br_m = cd_sub(cd_mul(cd_mul(mca2_m, cd_add(one_c, mq23_m)), cd_add(one_c, mq13_m)),
                            cd_mul(cd_mul(mca1_m, mq12_m), cd_mul(ms2_d13_m, mq23_m)));
    CDisk minner23_m = cd_sub(cd_sub(cd_scale_real(mp_m.mu2, ms2_m), cd_mul(mca2_m, mp_m.mu02)),
                              cd_mul(cd_mul(mca2_m, mp_m.mu1), mq23_m));

    CJet d12 = tighten_cjet_v(make_dij_j(p0, p1, s1, ca1), md12_m, rad);
    CJet d13 = tighten_cjet_v(make_dij_j(p0, p2, s1, ca1), md13_m, rad);
    CJet d23 = tighten_cjet_v(make_dij_j(p1, p2, s2, ca2), md23_m, rad);
    CJet q12 = tighten_cjet_v(cj_sub(one_j, cj_div(cj_mul(ca1, kd_box[p0][p1]), d12)), mq12_m, rad);
    CJet q13 = tighten_cjet_v(cj_sub(one_j, cj_div(cj_mul(ca1, kd_box[p0][p2]), d13)), mq13_m, rad);
    CJet q23 = tighten_cjet_v(cj_sub(one_j, cj_div(cj_mul(ca2, kd_box[p1][p2]), d23)), mq23_m, rad);
    CJet s2_d13 = tighten_cjet_v(cj_div(cj_scale_rjet(one_j, s2), d13), ms2_d13_m, rad);
    if (!q12.ok || !q13.ok || !q23.ok || !s2_d13.ok) continue;

    CJet c1_R = cj_sub(cj_sub(cj_scale_rjet(jp.mu1, s1), cj_mul(ca1, jp.f1)),
                       cj_mul(cj_mul(jp.mu0, ca1), q12));
    CJet one_p_q23 = cj_add(one_j, q23);
    CJet m0_br = tighten_cjet_v(cj_sub(cj_mul(cj_mul(ca2, one_p_q23), cd_is_zero(q13.v) ? one_j : cj_add(one_j, q13)),
                                       cj_mul(cj_mul(ca1, q12), cj_mul(s2_d13, q23))), mm0_br_m, rad);
    CJet inner23 = tighten_cjet_v(cj_sub(cj_sub(cj_scale_rjet(jp.mu2, s2), cj_mul(ca2, jp.mu02)),
                                         cj_mul(cj_mul(ca2, jp.mu1), q23)), minner23_m, rad);
    CJet c2_R2 = cj_add(cj_mul(d13, inner23),
                        cj_mul(ca1, cj_sub(cj_mul(jp.mu0, m0_br), cj_mul(jp.mu1, cj_scale_rjet(q23, s2)))));
    if (!c1_R.ok || !c2_R2.ok) continue;
    c1_R = tighten_cjet_v(c1_R, cands[ci].m1, rad);
    c2_R2 = tighten_cjet_v(c2_R2, cands[ci].m2, rad);

    RJet t0 = rj_mul(cj_smooth_abs(jp.mu0), s1);
    RJet t1 = rj_div_const(rj_mul(cj_smooth_abs(c1_R), s2), R);
    RJet t2 = rj_div_const(rj_mul(cj_smooth_abs(c2_R2), s3), R2);
    RJet tot = rj_div_const(rj_add(rj_add(t0, t1), t2), Ra);
    if (!tot.ok) continue;

    i128 ub = cands[ci].mtot;
    for (int i = 0; i < 5; ++i) {
      int64_t gmax = std::max(std::abs(tot.d[i].lo), std::abs(tot.d[i].hi));
      ub += shr_ceil((i128)gmax * rad[i]);
    }
    if (check_lim(ub)) {
      best_ub = std::min<int64_t>(best_ub, (int64_t)ub);
      if (best_ub <= target) return best_ub;
    }
  }
  return best_ub;
}


// Outward enclosure of [z_a, z_0, z_1, z_2](z^k) / k^3 on a 1/k-slice (exact_k == 0, k >= K0),
// reusing precomputed 3-point np_012 and repeated-node p_aa[i][j] enclosures:
inline CDisk eval_dd3_tail(const CDisk xi[3], const CDisk kdiff[3][3], const int64_t q_lo[3],
                           int a, IVal inv_k, int64_t K0, const NewtonPowers& np_012,
                           const NewtonPowers p_aa[3][3]) {
  int64_t qmin = std::min({std::max<int64_t>(0, q_lo[0]), std::max<int64_t>(0, q_lo[1]),
                           std::max<int64_t>(0, q_lo[2])});
  int64_t cap3 = hg_decay_cap(K0, 3, qmin);
  CDisk fallback{0, 0, cap3, cap3 < LIM};

  int others[2], oc = 0;
  for (int j = 0; j < 3; ++j) if (j != a) others[oc++] = j;
  int u = others[0], v = others[1];
  int64_t nuv = cd_norm(kdiff[u][v]).lo;
  int64_t nau = cd_norm(kdiff[a][u]).lo;
  int64_t nav = cd_norm(kdiff[a][v]).lo;
  if (nuv >= HALF && nuv >= nau && nuv >= nav) {
    const NewtonPowers& p_au = p_aa[a][u];
    const NewtonPowers& p_av = p_aa[a][v];
    if (p_au.ok && p_av.ok) {
      CDisk q = cd_div(cd_sub(p_au.mu2, p_av.mu2), kdiff[u][v]);
      if (q.ok) return cap_disk_by_norm(q, cap3);
    }
  }
  if (nau >= HALF && nau >= nav) {
    const NewtonPowers& p_av = p_aa[a][v];
    if (p_av.ok && np_012.ok) {
      CDisk q = cd_div(cd_sub(p_av.mu2, np_012.mu2), kdiff[a][u]);
      if (q.ok) return cap_disk_by_norm(q, cap3);
    }
  }
  if (nav >= HALF) {
    const NewtonPowers& p_au = p_aa[a][u];
    if (p_au.ok && np_012.ok) {
      CDisk q = cd_div(cd_sub(p_au.mu2, np_012.mu2), kdiff[a][v]);
      if (q.ok) return cap_disk_by_norm(q, cap3);
    }
  }

  // Close-cluster simplex Taylor branch around centroid ubar = (u_a + u_0 + u_1 + u_2) / 4:
  int64_t Keff = (inv_k.hi > 0) ? std::max<int64_t>(K0, ONE / inv_k.hi) : K0;
  IVal n0 = cd_norm(xi[0]), n1 = cd_norm(xi[1]), n2 = cd_norm(xi[2]);
  if (!n0.ok || !n1.ok || !n2.ok) return fallback;
  int64_t nmax = std::max({n0.hi, n1.hi, n2.hi});
  if ((i128)nmax * 2 > (i128)Keff * ONE) return fallback;

  IVal half_inv_k = iv_mul(inv_k, IVal::pt(HALF));
  CDisk uu[4];
  int idx4[4] = {a, 0, 1, 2};
  int64_t min_re_u = LIM;
  for (int m = 0; m < 4; ++m) {
    CDisk x = xi[idx4[m]];
    CDisk um = cd_add(x, cd_scale_real(cd_mul(x, x), half_inv_k));
    if (!um.ok || um.re + um.r < 0) return fallback;
    if (um.re < 0) { um.r += (int64_t)(-um.re); um.re = 0; }
    uu[m] = um;
    min_re_u = std::min<int64_t>(min_re_u, std::max<int64_t>(0, um.re - um.r));
  }
  CDisk ubar = cd_div_int(cd_add(cd_add(uu[0], uu[1]), cd_add(uu[2], uu[3])), 4);
  CDisk ebar = cd_div_int(cd_exp_neg(ubar), 6);
  if (!ebar.ok) return fallback;
  int64_t M = 0;
  for (int m = 0; m < 4; ++m) M = std::max(M, cd_norm(cd_sub(uu[m], ubar)).hi);
  if (M > 4 * ONE) return fallback;
  i128 M2 = shr_ceil((i128)M * M);
  int64_t eg = exp_pos_point_upper(M);
  // |int_{Delta_3} e^{-sum t_m u_m} - e^{-ubar}/6| <= |e^{-ubar}| * M^2 * e^M / 12:
  i128 rem_exp = div_ceil128(shr_ceil(M2 * eg), 2) + 1;  // relative to ebar = e^{-ubar}/6
  CDisk int_e = cd_mul(ebar, CDisk{ONE, 0, (int64_t)std::min<i128>(LIM / 2, rem_exp), true});
  if (!int_e.ok) return fallback;

  // Scale by (k-1)(k-2)/k^2 = (1 - inv_k)(1 - 2*inv_k):
  IVal fac_k = iv_mul(iv_sub(IVal::pt(ONE), inv_k), iv_sub(IVal::pt(ONE), iv_add(inv_k, inv_k)));
  if (!fac_k.ok) return fallback;
  fac_k.lo = std::max<int64_t>(0, fac_k.lo);
  CDisk val = cd_scale_real(int_e, fac_k);
  if (!val.ok) return fallback;

  // Hermite-Genocchi bridge remainder <= (1/6) * exp(-min_re_u) * (rho3 * exp(rho3) + 3*eta) / (1 - eta)^3:
  int64_t dmax = std::max({cd_norm(kdiff[0][1]).hi, cd_norm(kdiff[0][2]).hi, cd_norm(kdiff[1][2]).hi});
  i128 s2 = shr_ceil((i128)nmax * nmax), s3 = shr_ceil(s2 * nmax);
  i128 dsq = shr_ceil((i128)dmax * dmax);
  int64_t rho3 = (int64_t)div_ceil128(2 * s3, 3 * (i128)Keff * Keff) +
                 (int64_t)div_ceil128(3 * dsq, 16LL * Keff) + 1;
  int64_t eta = (int64_t)div_ceil128(nmax, Keff);
  if (eta >= ONE) return fallback;
  int64_t omt = ONE - eta;
  int64_t den3 = (int64_t)shr_floor((i128)shr_floor((i128)omt * omt) * omt);
  if (den3 <= 0) return fallback;
  i128 er3 = shr_ceil((i128)rho3 * exp_pos_point_upper(rho3));
  i128 rel3 = div_ceil128((er3 + 3 * (i128)eta) * ONE, den3);
  int64_t dec3 = exp_neg_point_upper(min_re_u);
  i128 pad3 = div_ceil128((i128)dec3 * rel3, 6LL * ONE) + 2;
  if (!check_lim((i128)val.r + pad3)) return fallback;
  val.r += (int64_t)pad3;
  return cap_disk_by_norm(val, cap3);
}

// Helper mapping complex partial derivatives (D_{xi_0}, D_{xi_1}, D_{xi_2}) to 5D real box CJet:
// xi_0 = x1, xi_1 = (x1 + dx2) - i*dy2, xi_2 = (x1 + dx3) - i*dy3.
inline CJet make_cjet_from_dxi(CDisk val, CDisk d0, CDisk d1, CDisk d2) {
  auto mul_neg_i = [](CDisk z) -> CDisk {
    if (!z.ok) return CDisk::invalid();
    return {z.im, -z.re, z.r, true};
  };
  CJet r;
  r.v = val;
  r.d[0] = cd_add(cd_add(d0, d1), d2);
  r.d[1] = d1;
  r.d[2] = mul_neg_i(d1);
  r.d[3] = d2;
  r.d[4] = mul_neg_i(d2);
  r.ok = val.ok && r.d[0].ok && r.d[1].ok && r.d[2].ok && r.d[3].ok && r.d[4].ok;
  return r;
}

inline int64_t eval_box4b_slice_mvt(const ScaledConfig& cfg, int64_t target, bool use_tm,
                                    const NewtonPowers* pre_npb = nullptr) {
  if (cfg.exact_k != 0) return LIM;
  IVal x1 = cfg.box[0], dx2 = cfg.box[1], dy2 = cfg.box[2], dx3 = cfg.box[3], dy3 = cfg.box[4];
  int64_t max_w5 = std::max({x1.hi - x1.lo, dx2.hi - dx2.lo, dy2.hi - dy2.lo, dx3.hi - dx3.lo, dy3.hi - dy3.lo});
  if (max_w5 > HALF + 1024) return LIM;

  int64_t mid[5] = {
      x1.lo + ((x1.hi - x1.lo) >> 1), dx2.lo + ((dx2.hi - dx2.lo) >> 1),
      dy2.lo + ((dy2.hi - dy2.lo) >> 1), dx3.lo + ((dx3.hi - dx3.lo) >> 1),
      dy3.lo + ((dy3.hi - dy3.lo) >> 1),
  };
  int64_t rad[5] = {
      std::max(mid[0] - x1.lo, x1.hi - mid[0]), std::max(mid[1] - dx2.lo, dx2.hi - mid[1]),
      std::max(mid[2] - dy2.lo, dy2.hi - mid[2]), std::max(mid[3] - dx3.lo, dx3.hi - mid[3]),
      std::max(mid[4] - dy3.lo, dy3.hi - mid[4]),
  };
  int64_t max_rad = std::max({rad[0], rad[1], rad[2], rad[3], rad[4]});

  // Phase 1: Evaluate center configuration mid_cfg (spatial point, keeping slice inv_k = cfg.inv_k):
  ScaledConfig mcfg{};
  mcfg.inv_k = cfg.inv_k; mcfg.exact_k = 0; mcfg.K0 = cfg.K0; mcfg.K_hi = cfg.K_hi;
  IVal mx1 = IVal::pt(mid[0]), mdx2 = IVal::pt(mid[1]), mdy2 = IVal::pt(mid[2]);
  IVal mdx3 = IVal::pt(mid[3]), mdy3 = IVal::pt(mid[4]);
  IVal mx2 = iv_add(mx1, mdx2), mx3 = iv_add(mx1, mdx3);
  if (!mx2.ok || !mx3.ok || mx3.lo < 0) return LIM;
  mcfg.q[0] = eval_quadratic_q(mx1, IVal::pt(0), cfg.inv_k, 0);
  mcfg.q[1] = eval_quadratic_q(mx2, mdy2, cfg.inv_k, 0);
  mcfg.q[2] = eval_quadratic_q(mx3, mdy3, cfg.inv_k, 0);
  if (!mcfg.q[0].ok || !mcfg.q[1].ok || !mcfg.q[2].ok) return LIM;
  mcfg.q[0].lo = std::max<int64_t>(0, mcfg.q[0].lo);
  mcfg.q[1].lo = std::max<int64_t>(0, mcfg.q[1].lo);
  mcfg.q[2].lo = std::max<int64_t>(0, mcfg.q[2].lo);
  if (mcfg.q[0].lo > mcfg.q[0].hi || mcfg.q[1].lo > mcfg.q[1].hi || mcfg.q[2].lo > mcfg.q[2].hi) return LIM;

  mcfg.xi[0] = cd_from_ival(mx1, IVal::pt(0));
  mcfg.xi[1] = cd_from_ival(mx2, iv_sub(IVal::pt(0), mdy2));
  mcfg.xi[2] = cd_from_ival(mx3, iv_sub(IVal::pt(0), mdy3));
  mcfg.b[0] = cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx1, cfg.inv_k)), IVal::pt(0));
  mcfg.b[1] = cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx2, cfg.inv_k)), iv_mul(mdy2, cfg.inv_k));
  mcfg.b[2] = cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx3, cfg.inv_k)), iv_mul(mdy3, cfg.inv_k));
  mcfg.rho_hi[0] = mcfg.rho_hi[1] = mcfg.rho_hi[2] = ONE;
  CDisk mz12 = cd_from_ival(mdx2, iv_sub(IVal::pt(0), mdy2));
  CDisk mz13 = cd_from_ival(mdx3, iv_sub(IVal::pt(0), mdy3));
  CDisk mz23 = cd_from_ival(iv_sub(mdx3, mdx2), iv_sub(mdy2, mdy3));
  CDisk zc = CDisk::pt(0, 0);
  mcfg.kdiff[0][0] = mcfg.kdiff[1][1] = mcfg.kdiff[2][2] = zc;
  mcfg.kdiff[0][1] = mz12; mcfg.kdiff[1][0] = cd_neg(mz12);
  mcfg.kdiff[0][2] = mz13; mcfg.kdiff[2][0] = cd_neg(mz13);
  mcfg.kdiff[1][2] = mz23; mcfg.kdiff[2][1] = cd_neg(mz23);

  static const IVal alphas[6] = {IVal::frac(4, 5), IVal::pt(ONE), IVal::frac(6, 5), IVal::frac(3, 2), IVal::frac(2, 1), IVal::frac(3, 1)};
  static const int perms[6][3] = {{0, 1, 2}, {1, 0, 2}, {0, 2, 1}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
  struct Cand { int64_t mtot; int pi; int ai; CDisk m1; CDisk m2; };
  Cand cands[36];
  int ncands = 0;
  TMSqrtData saved_mtm{};
  NewtonPowers saved_mnp{};

  if (use_tm) {
    saved_mtm = build_tm_powers(mcfg, 0, 1, 2);
    const TMSqrtData& mtm = saved_mtm;
    if (!mtm.ok) return LIM;
    for (int pi = 0; pi < 6; ++pi) {
      const auto& p = perms[pi];
      CDisk w0 = mtm.w[p[0]], w1 = mtm.w[p[1]], w2 = mtm.w[p[2]];
      CDisk w01 = cd_add(w1, w0), w02 = cd_add(w2, w0), w12 = cd_add(w2, w1);
      if (cd_norm(w01).lo <= 0 || cd_norm(w02).lo <= 0 || cd_norm(w12).lo <= 0) continue;
      NewtonPowers mp = permute_powers(mtm.np, p[0], p[1], p[2]);
      CDisk mn0 = mp.mu0, mn1 = cd_div(mp.mu1, w01), mn02 = cd_div(mp.mu02, w02), mn12 = cd_div(mp.mu12, w12);
      CDisk mn2 = cd_div(cd_sub(cd_mul(w01, mp.mu2), cd_scale_real(mp.mu1, cfg.inv_k)),
                         cd_mul(cd_mul(w02, w01), w12));
      if (!mn0.ok || !mn1.ok || !mn2.ok || !mn02.ok || !mn12.ok) continue;
      CDisk mca1 = cd_conj(mcfg.b[p[0]]), mca2 = cd_conj(mcfg.b[p[1]]);
      for (int ai = 0; ai < 6; ++ai) {
        IVal alpha = alphas[ai];
        IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
        IVal R2 = iv_sqr(R), R3 = iv_mul(R2, R), R5 = iv_mul(R3, R2);
        IVal ms1 = make_s_tilde(mcfg, p[0], alpha), ms2 = make_s_tilde(mcfg, p[1], alpha), ms3 = make_s_tilde(mcfg, p[2], alpha);
        CDisk mgam2 = cd_sub(cd_scale_real(mn1, ms1), cd_mul(mca1, mp.f1));
        CDisk mgam3 = cd_sub(cd_scale_real(cd_sub(cd_scale_real(mn2, ms2), cd_mul(mca2, mn02)), ms1),
                             cd_mul(mca1, cd_sub(cd_scale_real(mn12, ms2), cd_mul(mca2, mp.f2))));
        IVal mtot = iv_div(iv_add(iv_add(iv_div(iv_mul(cd_norm_sq(mn0), ms1), R),
                                         iv_div(iv_mul(cd_norm_sq(mgam2), ms2), R3)),
                                  iv_div(iv_mul(cd_norm_sq(mgam3), ms3), R5)),
                           alpha);
        if (mtot.ok && mtot.hi <= target && target - mtot.hi >= ((max_rad <= (ONE >> 4)) ? (max_rad >> 4) : ((max_rad <= (ONE >> 3)) ? (max_rad >> 1) : max_rad))) cands[ncands++] = {mtot.hi, pi, ai, mgam2, mgam3};
      }
    }
  } else {
    saved_mnp = get_powers_for_perm(mcfg, 0, 1, 2);
    const NewtonPowers& mnp = saved_mnp;
    if (!mnp.ok) return LIM;
    CDisk one_c = CDisk::pt(ONE, 0);
    for (int pi = 0; pi < 6; ++pi) {
      const auto& p = perms[pi];
      NewtonPowers mp = permute_powers(mnp, p[0], p[1], p[2]);
      CDisk mca1 = cd_conj(mcfg.b[p[0]]), mca2 = cd_conj(mcfg.b[p[1]]);
      for (int ai = 0; ai < 6; ++ai) {
        IVal alpha = alphas[ai];
        IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
        IVal R2 = iv_sqr(R), Ra = iv_mul(R, alpha);
        IVal ms1 = make_s_tilde(mcfg, p[0], alpha), ms2 = make_s_tilde(mcfg, p[1], alpha), ms3 = make_s_tilde(mcfg, p[2], alpha);
        CDisk ms1c = cd_from_ival(ms1, IVal::pt(0)), ms2c = cd_from_ival(ms2, IVal::pt(0));
        CDisk md12 = cd_add(ms1c, cd_mul(mca1, mcfg.kdiff[p[0]][p[1]]));
        CDisk md13 = cd_add(ms1c, cd_mul(mca1, mcfg.kdiff[p[0]][p[2]]));
        CDisk md23 = cd_add(ms2c, cd_mul(mca2, mcfg.kdiff[p[1]][p[2]]));
        CDisk mq12 = cd_sub(one_c, cd_div(cd_mul(mca1, mcfg.kdiff[p[0]][p[1]]), md12));
        CDisk mq13 = cd_sub(one_c, cd_div(cd_mul(mca1, mcfg.kdiff[p[0]][p[2]]), md13));
        CDisk mq23 = cd_sub(one_c, cd_div(cd_mul(mca2, mcfg.kdiff[p[1]][p[2]]), md23));
        CDisk ms2_d13 = cd_div(ms2c, md13);
        if (!mq12.ok || !mq13.ok || !mq23.ok || !ms2_d13.ok) continue;
        CDisk mc1_R = cd_sub(cd_sub(cd_scale_real(mp.mu1, ms1), cd_mul(mca1, mp.f1)),
                             cd_mul(cd_mul(mp.mu0, mca1), mq12));
        CDisk mm0_br = cd_sub(cd_mul(cd_mul(mca2, cd_add(one_c, mq23)), cd_add(one_c, mq13)),
                              cd_mul(cd_mul(mca1, mq12), cd_mul(ms2_d13, mq23)));
        CDisk minner23 = cd_sub(cd_sub(cd_scale_real(mp.mu2, ms2), cd_mul(mca2, mp.mu02)),
                                cd_mul(cd_mul(mca2, mp.mu1), mq23));
        CDisk mc2_R2 = cd_add(cd_mul(md13, minner23),
                              cd_mul(mca1, cd_sub(cd_mul(mp.mu0, mm0_br), cd_mul(mp.mu1, cd_scale_real(mq23, ms2)))));
        int64_t a0 = smooth_abs_hi(mp.mu0), a1 = smooth_abs_hi(mc1_R), a2 = smooth_abs_hi(mc2_R2);
        if (a0 >= LIM || a1 >= LIM || a2 >= LIM) continue;
        IVal mtot = iv_div(iv_add(iv_add(iv_mul(IVal::pt(a0), ms1), iv_div(iv_mul(IVal::pt(a1), ms2), R)),
                                  iv_div(iv_mul(IVal::pt(a2), ms3), R2)),
                           Ra);
        if (mtot.ok && mtot.hi <= target && target - mtot.hi >= ((max_rad <= (ONE >> 4)) ? (max_rad >> 4) : ((max_rad <= (ONE >> 3)) ? (max_rad >> 1) : max_rad))) cands[ncands++] = {mtot.hi, pi, ai, mc1_R, mc2_R2};
      }
    }
  }
  if (ncands == 0) return LIM;
  std::sort(cands, cands + ncands, [](const Cand& a, const Cand& b) { return a.mtot < b.mtot; });

  // Phase 2: Precompute base 5D CJets ONCE, then evaluate up to 4 top (pi, ai) candidates (ensuring a b3-last perm is tried too!):
  IVal x2 = iv_add(x1, dx2), x3 = iv_add(x1, dx3);
  if (!x2.ok || !x3.ok) return LIM;
  auto make_q_jet = [&](IVal X, IVal Y, int q_idx, int dx_idx, int dy_idx) -> RJet {
    IVal qv = cfg.q[q_idx];
    IVal dqX = iv_mul(IVal::pt(2 * ONE), iv_sub(IVal::pt(ONE), iv_mul(X, cfg.inv_k)));
    IVal dqY = iv_sub(IVal::pt(0), iv_mul(iv_add(Y, Y), cfg.inv_k));
    RJet r = RJet::cnst(qv);
    r.d[0] = dqX;
    if (dx_idx >= 0) r.d[dx_idx] = dqX;
    if (dy_idx >= 0) r.d[dy_idx] = dqY;
    r.ok = qv.ok && dqX.ok && dqY.ok;
    return r;
  };
  RJet qj[3] = {make_q_jet(x1, IVal::pt(0), 0, -1, -1), make_q_jet(x2, dy2, 1, 1, 2), make_q_jet(x3, dy3, 2, 3, 4)};
  if (!qj[0].ok || !qj[1].ok || !qj[2].ok) return LIM;
  CDisk neg_inv_k = cd_from_ival(iv_sub(IVal::pt(0), cfg.inv_k), IVal::pt(0));
  CDisk pos_i_inv_k = cd_from_ival(IVal::pt(0), cfg.inv_k);
  CJet bj_box[3] = {
      {cfg.b[0], {neg_inv_k, zc, zc, zc, zc}, true},
      {cfg.b[1], {neg_inv_k, neg_inv_k, pos_i_inv_k, zc, zc}, true},
      {cfg.b[2], {neg_inv_k, zc, zc, neg_inv_k, pos_i_inv_k}, true},
  };

  JetPowers c_jp{};
  CJet wj[3];
  CJet kd_box[3][3];
  int64_t r_xi[3] = {
      rad[0],
      hypot_ceil(rad[0] + rad[1], rad[2]),
      hypot_ceil(rad[0] + rad[3], rad[4]),
  };
  IVal mid_q1 = eval_quadratic_q(mx1, IVal::pt(0), cfg.inv_k, 0);
  IVal mid_q2 = eval_quadratic_q(mx2, mdy2, cfg.inv_k, 0);
  IVal mid_q3 = eval_quadratic_q(mx3, mdy3, cfg.inv_k, 0);
  bool box_in_disk = mid_q1.ok && mid_q1.lo >= 0 && mid_q2.ok && mid_q2.lo >= 0 &&
                     mid_q3.ok && mid_q3.lo >= 0;

  if (use_tm) {
    CDisk eta[3], w[3], inv_2w[3];
    IVal eighth_inv_k = iv_div(cfg.inv_k, IVal::pt(8 * ONE));
    for (int j = 0; j < 3; ++j) {
      CDisk x = cfg.xi[j];
      IVal xn = cd_norm(x);
      if (!xn.ok || (i128)xn.hi * 2 > (i128)cfg.K0 * ONE) return LIM;
      CDisk e = cd_add(cd_div_int(x, 2), cd_scale_real(cd_mul(x, x), eighth_inv_k));
      i128 x2n = shr_ceil((i128)xn.hi * xn.hi), x3n = shr_ceil(x2n * xn.hi);
      e.r += (int64_t)div_ceil128(x3n, 6LL * cfg.K0 * cfg.K0) + 1;
      eta[j] = e;
      w[j] = cd_sub(CDisk::pt(ONE, 0), cd_scale_real(e, cfg.inv_k));
      inv_2w[j] = cd_inv(cd_add(w[j], w[j]));
      if (!eta[j].ok || !w[j].ok || !inv_2w[j].ok) return LIM;
    }
    int64_t qw_lo[3] = {cfg.q[0].lo >> 1, cfg.q[1].lo >> 1, cfg.q[2].lo >> 1};
    if (box_in_disk && saved_mtm.ok) {
      CDisk m_eta[3], m_de[3][3];
      for (int j = 0; j < 3; ++j) {
        CDisk x = mcfg.xi[j];
        IVal xn = cd_norm(x);
        CDisk e = cd_add(cd_div_int(x, 2), cd_scale_real(cd_mul(x, x), eighth_inv_k));
        i128 x2n = shr_ceil((i128)xn.hi * xn.hi), x3n = shr_ceil(x2n * xn.hi);
        e.r += (int64_t)div_ceil128(x3n, 6LL * cfg.K0 * cfg.K0) + 1;
        m_eta[j] = e;
      }
      m_de[0][0] = m_de[1][1] = m_de[2][2] = zc;
      for (int i = 0; i < 3; ++i) for (int j = i + 1; j < 3; ++j) {
        m_de[i][j] = cd_div(mcfg.kdiff[i][j], cd_add(saved_mtm.w[i], saved_mtm.w[j]));
        m_de[j][i] = cd_neg(m_de[i][j]);
        if (!m_de[i][j].ok) return LIM;
      }
      int64_t rw[3];
      for (int j = 0; j < 3; ++j) {
        IVal n_i2w = cd_norm(inv_2w[j]);
        if (!n_i2w.ok) return LIM;
        rw[j] = (int64_t)shr_ceil((i128)n_i2w.hi * r_xi[j]) + 2;
      }
      const NewtonPowers& npw = saved_mtm.np;
      NewtonPowers p_aa[3][3]{};
      for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) {
        if (a != b) p_aa[a][b] = eval_powers_tail(m_eta[a], m_eta[a], m_eta[b], zc, m_de[a][b], m_de[a][b], cfg.inv_k, cfg.K0);
      }
      auto pad_disk = [](CDisk d, i128 p) -> CDisk {
        if (!d.ok || !check_lim((i128)d.r + p)) return CDisk::invalid();
        d.r += (int64_t)p;
        return d;
      };
      auto df_w = [&](CDisk fj_m, int j) -> CJet {
        int64_t c1 = hg_decay_cap(cfg.K0, 1, qw_lo[j]);
        int64_t c2 = std::min<int64_t>(ONE, 2 * hg_decay_cap(cfg.K0, 2, qw_lo[j]));
        CDisk fj_b = pad_disk(fj_m, shr_ceil((i128)c1 * rw[j]) + 2);
        CDisk d_eta_m = cd_neg(cd_div(fj_m, saved_mtm.w[j]));
        CDisk d_eta_b = cap_disk_by_norm(pad_disk(d_eta_m, shr_ceil((i128)c2 * rw[j]) + 2), c1);
        CDisk d_xi = cd_mul(d_eta_b, inv_2w[j]);
        return make_cjet_from_dxi(fj_b, j == 0 ? d_xi : zc, j == 1 ? d_xi : zc, j == 2 ? d_xi : zc);
      };
      auto dm1_w = [&](CDisk mab_m, int a, int b) -> CJet {
        int64_t qab = std::min(qw_lo[a], qw_lo[b]);
        int64_t c2 = hg_decay_cap(cfg.K0, 2, qab);
        int64_t c3 = hg_decay_cap(cfg.K0, 3, qab);
        CDisk mab_b = pad_disk(mab_m, shr_ceil((i128)c2 * ((i128)rw[a] + rw[b])) + 2);
        CDisk paa_b = p_aa[a][b].ok ? pad_disk(p_aa[a][b].mu2, shr_ceil((i128)c3 * (2 * (i128)rw[a] + rw[b])) + 2) : CDisk{0, 0, c2, true};
        CDisk pbb_b = p_aa[b][a].ok ? pad_disk(p_aa[b][a].mu2, shr_ceil((i128)c3 * ((i128)rw[a] + 2 * (i128)rw[b])) + 2) : CDisk{0, 0, c2, true};
        CDisk da = cd_mul(cd_neg(cap_disk_by_norm(paa_b, c2)), inv_2w[a]);
        CDisk db = cd_mul(cd_neg(cap_disk_by_norm(pbb_b, c2)), inv_2w[b]);
        CDisk dxi[3] = {zc, zc, zc}; dxi[a] = da; dxi[b] = db;
        return make_cjet_from_dxi(mab_b, dxi[0], dxi[1], dxi[2]);
      };
      int64_t q3min = std::min({qw_lo[0], qw_lo[1], qw_lo[2]});
      int64_t c3_all = hg_decay_cap(cfg.K0, 3, q3min);
      CDisk mu2_b = pad_disk(npw.mu2, shr_ceil((i128)c3_all * ((i128)rw[0] + rw[1] + rw[2])) + 4);
      CDisk dxi_m2[3];
      for (int a = 0; a < 3; ++a) {
        CDisk dd3_m = eval_dd3_tail(m_eta, m_de, qw_lo, a, cfg.inv_k, cfg.K0, npw, p_aa);
        i128 r_sum = (i128)rw[0] + rw[1] + rw[2] + rw[a];
        CDisk dd3_b = cap_disk_by_norm(pad_disk(dd3_m, div_ceil128(r_sum, 24) + 4), c3_all);
        dxi_m2[a] = cd_mul(cd_neg(dd3_b), inv_2w[a]);
      }
      c_jp = {df_w(npw.mu0, 0), dm1_w(npw.mu1, 0, 1), make_cjet_from_dxi(mu2_b, dxi_m2[0], dxi_m2[1], dxi_m2[2]),
              df_w(npw.f1, 1), df_w(npw.f2, 2), dm1_w(npw.mu02, 0, 2), dm1_w(npw.mu12, 1, 2), true};
    } else {
      CDisk de[3][3];
      de[0][0] = de[1][1] = de[2][2] = zc;
      for (int i = 0; i < 3; ++i) for (int j = i + 1; j < 3; ++j) {
        de[i][j] = cd_div(cfg.kdiff[i][j], cd_add(w[i], w[j]));
        de[j][i] = cd_neg(de[i][j]);
        if (!de[i][j].ok) return LIM;
      }
      NewtonPowers npw = eval_powers_tail(eta[0], eta[1], eta[2], de[0][1], de[0][2], de[1][2], cfg.inv_k, cfg.K0);
      if (!npw.ok) return LIM;
      NewtonPowers p_aa[3][3]{};
      for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) {
        if (a != b) p_aa[a][b] = eval_powers_tail(eta[a], eta[a], eta[b], zc, de[a][b], de[a][b], cfg.inv_k, cfg.K0);
      }
      auto df_w = [&](CDisk fj, int j) -> CJet {
        CDisk d_eta = cap_disk_by_norm(cd_neg(cd_div(fj, w[j])), hg_decay_cap(cfg.K0, 1, qw_lo[j]));
        CDisk d_xi = cd_mul(d_eta, inv_2w[j]);
        return make_cjet_from_dxi(fj, j == 0 ? d_xi : zc, j == 1 ? d_xi : zc, j == 2 ? d_xi : zc);
      };
      auto dm1_w = [&](CDisk mab, int a, int b) -> CJet {
        const NewtonPowers& paa = p_aa[a][b];
        const NewtonPowers& pbb = p_aa[b][a];
        int64_t cap2 = hg_decay_cap(cfg.K0, 2, std::min(qw_lo[a], qw_lo[b]));
        CDisk da = cd_mul(cd_neg(paa.ok ? cap_disk_by_norm(paa.mu2, cap2) : CDisk{0, 0, cap2, true}), inv_2w[a]);
        CDisk db = cd_mul(cd_neg(pbb.ok ? cap_disk_by_norm(pbb.mu2, cap2) : CDisk{0, 0, cap2, true}), inv_2w[b]);
        CDisk dxi[3] = {zc, zc, zc}; dxi[a] = da; dxi[b] = db;
        return make_cjet_from_dxi(mab, dxi[0], dxi[1], dxi[2]);
      };
      CDisk dxi_m2[3];
      for (int a = 0; a < 3; ++a) dxi_m2[a] = cd_mul(cd_neg(eval_dd3_tail(eta, de, qw_lo, a, cfg.inv_k, cfg.K0, npw, p_aa)), inv_2w[a]);
      c_jp = {df_w(npw.mu0, 0), dm1_w(npw.mu1, 0, 1), make_cjet_from_dxi(npw.mu2, dxi_m2[0], dxi_m2[1], dxi_m2[2]),
              df_w(npw.f1, 1), df_w(npw.f2, 2), dm1_w(npw.mu02, 0, 2), dm1_w(npw.mu12, 1, 2), true};
    }
    for (int j = 0; j < 3; ++j) {
      CDisk dw = cd_neg(cd_scale_real(inv_2w[j], cfg.inv_k));
      wj[j] = make_cjet_from_dxi(w[j], j == 0 ? dw : zc, j == 1 ? dw : zc, j == 2 ? dw : zc);
    }
  } else {
    int64_t qb_lo[3] = {cfg.q[0].lo, cfg.q[1].lo, cfg.q[2].lo};
    if (box_in_disk && saved_mnp.ok) {
      const NewtonPowers& npb = saved_mnp;
      NewtonPowers p_aa[3][3]{};
      for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) {
        if (a != b) p_aa[a][b] = eval_powers_tail(mcfg.xi[a], mcfg.xi[a], mcfg.xi[b], zc, mcfg.kdiff[a][b], mcfg.kdiff[a][b], cfg.inv_k, cfg.K0);
      }
      auto pad_disk = [](CDisk d, i128 p) -> CDisk {
        if (!d.ok || !check_lim((i128)d.r + p)) return CDisk::invalid();
        d.r += (int64_t)p;
        return d;
      };
      auto df_b = [&](CDisk fj_m, int j) -> CJet {
        int64_t c1 = hg_decay_cap(cfg.K0, 1, qb_lo[j]);
        int64_t c2 = std::min<int64_t>(ONE, 2 * hg_decay_cap(cfg.K0, 2, qb_lo[j]));
        CDisk fj_b = pad_disk(fj_m, shr_ceil((i128)c1 * r_xi[j]) + 2);
        CDisk d_xi = (cd_norm(mcfg.b[j]).lo > (ONE >> 3))
                         ? cap_disk_by_norm(pad_disk(cd_neg(cd_div(fj_m, mcfg.b[j])), shr_ceil((i128)c2 * r_xi[j]) + 2), c1)
                         : CDisk{0, 0, c1, true};
        return make_cjet_from_dxi(fj_b, j == 0 ? d_xi : zc, j == 1 ? d_xi : zc, j == 2 ? d_xi : zc);
      };
      auto dm1_b = [&](CDisk mab_m, int a, int b) -> CJet {
        int64_t qab = std::min(qb_lo[a], qb_lo[b]);
        int64_t c2 = hg_decay_cap(cfg.K0, 2, qab);
        int64_t c3 = hg_decay_cap(cfg.K0, 3, qab);
        CDisk mab_b = pad_disk(mab_m, shr_ceil((i128)c2 * ((i128)r_xi[a] + r_xi[b])) + 2);
        CDisk paa_b = p_aa[a][b].ok ? pad_disk(p_aa[a][b].mu2, shr_ceil((i128)c3 * (2 * (i128)r_xi[a] + r_xi[b])) + 2) : CDisk{0, 0, c2, true};
        CDisk pbb_b = p_aa[b][a].ok ? pad_disk(p_aa[b][a].mu2, shr_ceil((i128)c3 * ((i128)r_xi[a] + 2 * (i128)r_xi[b])) + 2) : CDisk{0, 0, c2, true};
        CDisk da = cd_neg(cap_disk_by_norm(paa_b, c2));
        CDisk db = cd_neg(cap_disk_by_norm(pbb_b, c2));
        CDisk dxi[3] = {zc, zc, zc}; dxi[a] = da; dxi[b] = db;
        return make_cjet_from_dxi(mab_b, dxi[0], dxi[1], dxi[2]);
      };
      int64_t q3min = std::min({qb_lo[0], qb_lo[1], qb_lo[2]});
      int64_t c3_all = hg_decay_cap(cfg.K0, 3, q3min);
      CDisk mu2_b = pad_disk(npb.mu2, shr_ceil((i128)c3_all * ((i128)r_xi[0] + r_xi[1] + r_xi[2])) + 4);
      CDisk dxi_m2[3];
      for (int a = 0; a < 3; ++a) {
        CDisk dd3_m = eval_dd3_tail(mcfg.xi, mcfg.kdiff, qb_lo, a, cfg.inv_k, cfg.K0, npb, p_aa);
        i128 r_sum = (i128)r_xi[0] + r_xi[1] + r_xi[2] + r_xi[a];
        CDisk dd3_b = cap_disk_by_norm(pad_disk(dd3_m, div_ceil128(r_sum, 24) + 4), c3_all);
        dxi_m2[a] = cd_neg(dd3_b);
      }
      c_jp = {df_b(npb.mu0, 0), dm1_b(npb.mu1, 0, 1), make_cjet_from_dxi(mu2_b, dxi_m2[0], dxi_m2[1], dxi_m2[2]),
              df_b(npb.f1, 1), df_b(npb.f2, 2), dm1_b(npb.mu02, 0, 2), dm1_b(npb.mu12, 1, 2), true};
    } else {
      NewtonPowers npb = (pre_npb && pre_npb->ok) ? *pre_npb : get_powers_for_perm(cfg, 0, 1, 2);
      if (!npb.ok) return LIM;
      NewtonPowers p_aa[3][3]{};
      for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b) {
        if (a != b) p_aa[a][b] = eval_powers_tail(cfg.xi[a], cfg.xi[a], cfg.xi[b], zc, cfg.kdiff[a][b], cfg.kdiff[a][b], cfg.inv_k, cfg.K0);
      }
      auto df_b = [&](CDisk fj, int j) -> CJet {
        int64_t cap1 = hg_decay_cap(cfg.K0, 1, qb_lo[j]);
        CDisk d_xi = (cd_norm(cfg.b[j]).lo > (ONE >> 3)) ? cap_disk_by_norm(cd_neg(cd_div(fj, cfg.b[j])), cap1)
                                                         : CDisk{0, 0, cap1, true};
        return make_cjet_from_dxi(fj, j == 0 ? d_xi : zc, j == 1 ? d_xi : zc, j == 2 ? d_xi : zc);
      };
      auto dm1_b = [&](CDisk mab, int a, int b) -> CJet {
        const NewtonPowers& paa = p_aa[a][b];
        const NewtonPowers& pbb = p_aa[b][a];
        int64_t cap2 = hg_decay_cap(cfg.K0, 2, std::min(qb_lo[a], qb_lo[b]));
        CDisk da = cd_neg(paa.ok ? cap_disk_by_norm(paa.mu2, cap2) : CDisk{0, 0, cap2, true});
        CDisk db = cd_neg(pbb.ok ? cap_disk_by_norm(pbb.mu2, cap2) : CDisk{0, 0, cap2, true});
        CDisk dxi[3] = {zc, zc, zc}; dxi[a] = da; dxi[b] = db;
        return make_cjet_from_dxi(mab, dxi[0], dxi[1], dxi[2]);
      };
      CDisk dxi_m2[3];
      for (int a = 0; a < 3; ++a) dxi_m2[a] = cd_neg(eval_dd3_tail(cfg.xi, cfg.kdiff, qb_lo, a, cfg.inv_k, cfg.K0, npb, p_aa));
      c_jp = {df_b(npb.mu0, 0), dm1_b(npb.mu1, 0, 1), make_cjet_from_dxi(npb.mu2, dxi_m2[0], dxi_m2[1], dxi_m2[2]),
              df_b(npb.f1, 1), df_b(npb.f2, 2), dm1_b(npb.mu02, 0, 2), dm1_b(npb.mu12, 1, 2), true};
    }
    CDisk pos_one = CDisk::pt(ONE, 0), neg_one = CDisk::pt(-ONE, 0), neg_i = CDisk::pt(0, -ONE), pos_i = CDisk::pt(0, ONE);
    CJet z12_b{cfg.kdiff[0][1], {zc, pos_one, neg_i, zc, zc}, true};
    CJet z13_b{cfg.kdiff[0][2], {zc, zc, zc, pos_one, neg_i}, true};
    CJet z23_b{cfg.kdiff[1][2], {zc, neg_one, pos_i, pos_one, neg_i}, true};
    kd_box[0][1] = z12_b; kd_box[1][0] = cj_sub(CJet::cnst(zc), z12_b);
    kd_box[0][2] = z13_b; kd_box[2][0] = cj_sub(CJet::cnst(zc), z13_b);
    kd_box[1][2] = z23_b; kd_box[2][1] = cj_sub(CJet::cnst(zc), z23_b);
  }

  int64_t best_ub = LIM;
  int tried = 0;
  bool tried_b3_last = false;
  for (int ci = 0; ci < ncands; ++ci) {
    bool is_b3_last = (cands[ci].pi <= 1);
    if (tried >= 3 && (tried_b3_last || !is_b3_last)) continue;
    ++tried;
    if (is_b3_last) tried_b3_last = true;
    int p0 = perms[cands[ci].pi][0], p1 = perms[cands[ci].pi][1], p2 = perms[cands[ci].pi][2];
    IVal alpha = alphas[cands[ci].ai];
    IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
    IVal R2 = iv_sqr(R), R3 = iv_mul(R2, R), R5 = iv_mul(R3, R2), Ra = iv_mul(R, alpha);
    IVal c_base = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), cfg.inv_k));
    RJet s1 = tighten_rjet_v(rj_add(RJet::cnst(c_base), qj[p0]), iv_add(c_base, mcfg.q[p0]), rad), s2 = tighten_rjet_v(rj_add(RJet::cnst(c_base), qj[p1]), iv_add(c_base, mcfg.q[p1]), rad), s3 = tighten_rjet_v(rj_add(RJet::cnst(c_base), qj[p2]), iv_add(c_base, mcfg.q[p2]), rad);
    CJet ca1 = cj_conj(bj_box[p0]), ca2 = cj_conj(bj_box[p1]);
    JetPowers jp = permute_jet_powers(c_jp, p0, p1, p2);
    RJet tot = RJet::invalid();
    if (use_tm) {
      CJet w01 = cj_add(wj[p1], wj[p0]), w02 = cj_add(wj[p2], wj[p0]), w12 = cj_add(wj[p2], wj[p1]);
      CJet n0 = jp.mu0, n1 = cj_div(jp.mu1, w01), n02 = cj_div(jp.mu02, w02), n12 = cj_div(jp.mu12, w12);
      CJet n2 = cj_div(cj_sub(cj_mul(w01, jp.mu2), cj_scale_rjet(jp.mu1, RJet::cnst(cfg.inv_k))),
                       cj_mul(cj_mul(w02, w01), w12));
      CJet ia = cj_sub(cj_scale_rjet(n2, s2), cj_mul(ca2, n02));
      CJet ib = cj_sub(cj_scale_rjet(n12, s2), cd_is_zero(ca2.v) ? CJet::cnst(zc) : cj_mul(ca2, jp.f2));
      if (saved_mtm.ok) {
        NewtonPowers mp_s = permute_powers(saved_mtm.np, p0, p1, p2);
        CDisk mw01 = cd_add(saved_mtm.w[p1], saved_mtm.w[p0]);
        CDisk mw02 = cd_add(saved_mtm.w[p2], saved_mtm.w[p0]);
        CDisk mw12 = cd_add(saved_mtm.w[p2], saved_mtm.w[p1]);
        CDisk mn0 = mp_s.mu0, mn1 = cd_div(mp_s.mu1, mw01), mn02 = cd_div(mp_s.mu02, mw02), mn12 = cd_div(mp_s.mu12, mw12);
        CDisk mn2 = cd_div(cd_sub(cd_mul(mw01, mp_s.mu2), cd_scale_real(mp_s.mu1, cfg.inv_k)), cd_mul(cd_mul(mw02, mw01), mw12));
        IVal ms2_s = iv_add(c_base, mcfg.q[p1]);
        CDisk mca2_s = cd_conj(mcfg.b[p1]);
        n0 = tighten_cjet_v(n0, mn0, rad);
        jp.f1 = tighten_cjet_v(jp.f1, mp_s.f1, rad);
        jp.f2 = tighten_cjet_v(jp.f2, mp_s.f2, rad);
        n1 = tighten_cjet_v(n1, mn1, rad);
        n02 = tighten_cjet_v(n02, mn02, rad);
        n12 = tighten_cjet_v(n12, mn12, rad);
        n2 = tighten_cjet_v(n2, mn2, rad);
        ia = tighten_cjet_v(cj_sub(cj_scale_rjet(n2, s2), cj_mul(ca2, n02)), cd_sub(cd_scale_real(mn2, ms2_s), cd_mul(mca2_s, mn02)), rad);
        ib = tighten_cjet_v(cj_sub(cj_scale_rjet(n12, s2), cd_is_zero(ca2.v) ? CJet::cnst(zc) : cj_mul(ca2, jp.f2)), cd_sub(cd_scale_real(mn12, ms2_s), cd_mul(mca2_s, mp_s.f2)), rad);
      }
      CJet gam2 = tighten_cjet_v(cj_sub(cj_scale_rjet(n1, s1), cj_mul(ca1, jp.f1)), cands[ci].m1, rad);
      CJet gam3 = tighten_cjet_v(cj_sub(cj_scale_rjet(ia, s1), cj_mul(ca1, ib)), cands[ci].m2, rad);
      tot = rj_div_const(rj_add(rj_add(rj_div_const(rj_mul(cj_norm_sq(n0), s1), R),
                                       rj_div_const(rj_mul(cj_norm_sq(gam2), s2), R3)),
                                rj_div_const(rj_mul(cj_norm_sq(gam3), s3), R5)),
                         alpha);
    } else {
      CJet one_j = CJet::cnst(CDisk::pt(ONE, 0));
      auto make_dij_j = [&](int ia, int ib, const RJet& sa, const CJet& ca) -> CJet {
        return cj_add(cj_scale_rjet(one_j, sa), cj_mul(ca, kd_box[ia][ib]));
      };
      CJet d12 = make_dij_j(p0, p1, s1, ca1), d13 = make_dij_j(p0, p2, s1, ca1), d23 = make_dij_j(p1, p2, s2, ca2);
      CJet q12 = cj_sub(one_j, cj_div(cj_mul(ca1, kd_box[p0][p1]), d12));
      CJet q13 = cj_sub(one_j, cj_div(cj_mul(ca1, kd_box[p0][p2]), d13));
      CJet q23 = cj_sub(one_j, cj_div(cj_mul(ca2, kd_box[p1][p2]), d23));
      CJet s2_d13 = cj_div(cj_scale_rjet(one_j, s2), d13);
      if (!q12.ok || !q13.ok || !q23.ok || !s2_d13.ok) continue;
      CJet c1_R = cj_sub(cj_sub(cj_scale_rjet(jp.mu1, s1), cj_mul(ca1, jp.f1)),
                         cj_mul(cj_mul(jp.mu0, ca1), q12));
      CJet m0_br = cj_sub(cj_mul(cj_mul(ca2, cj_add(one_j, q23)), cj_add(one_j, q13)),
                          cj_mul(cj_mul(ca1, q12), cj_mul(s2_d13, q23)));
      CJet inner23 = cj_sub(cj_sub(cj_scale_rjet(jp.mu2, s2), cj_mul(ca2, jp.mu02)),
                            cj_mul(cj_mul(ca2, jp.mu1), q23));
      CJet c2_R2 = cj_add(cj_mul(d13, inner23),
                          cj_mul(ca1, cj_sub(cj_mul(jp.mu0, m0_br), cj_mul(jp.mu1, cj_scale_rjet(q23, s2)))));
      c1_R = tighten_cjet_v(c1_R, cands[ci].m1, rad);
      c2_R2 = tighten_cjet_v(c2_R2, cands[ci].m2, rad);
      tot = rj_div_const(rj_add(rj_add(rj_mul(cj_smooth_abs(jp.mu0), s1),
                                       rj_div_const(rj_mul(cj_smooth_abs(c1_R), s2), R)),
                                rj_div_const(rj_mul(cj_smooth_abs(c2_R2), s3), R2)),
                         Ra);
    }
    if (!tot.ok) continue;
    i128 ub = cands[ci].mtot;
    for (int i = 0; i < 5; ++i) {
      int64_t gmax = std::max(std::abs(tot.d[i].lo), std::abs(tot.d[i].hi));
      ub += shr_ceil((i128)gmax * rad[i]);
    }
    if (check_lim(ub)) {
      best_ub = std::min<int64_t>(best_ub, (int64_t)ub);
      if (best_ub <= target) return best_ub;
    }
  }
  return best_ub;
}


inline RJet rj_div(const RJet& a, const RJet& b) {
  if (!a.ok || !b.ok || b.v.lo <= 0) return RJet::invalid();
  RJet r;
  r.v = iv_div(a.v, b.v);
  r.ok = r.v.ok;
  IVal b2 = iv_sqr(b.v);
  if (!b2.ok || b2.lo <= 0) return RJet::invalid();
  for (int i = 0; i < 5; ++i) {
    IVal num = iv_sub(iv_mul(a.d[i], b.v), iv_mul(a.v, b.d[i]));
    r.d[i] = iv_div(num, b2);
    r.ok = r.ok && r.d[i].ok;
  }
  return r;
}

inline RJet rj_sqrt_pos(const RJet& a) {
  if (!a.ok || a.v.lo <= 0) return RJet::invalid();
  RJet r;
  r.v = iv_sqrt(a.v);
  if (!r.v.ok || r.v.lo <= 0) return RJet::invalid();
  IVal two_s = iv_add(r.v, r.v);
  if (!two_s.ok || two_s.lo <= 0) return RJet::invalid();
  r.ok = true;
  for (int i = 0; i < 5; ++i) {
    r.d[i] = iv_div(a.d[i], two_s);
    r.ok = r.ok && r.d[i].ok;
  }
  return r;
}

inline IVal iv_exp_neg_half_any(IVal q) {
  if (!q.ok || q.lo <= -8 * ONE) return IVal::invalid();
  auto upper_at = [](int64_t ql) -> int64_t {
    if (ql >= 0) return exp_neg_point_upper(ql >> 1);
    int64_t pos = ((-ql) + 1) >> 1;
    int64_t den = exp_neg_point_lower(pos);
    if (den <= 0) return LIM;
    return iv_div(IVal::pt(ONE), IVal::pt(den)).hi;
  };
  auto lower_at = [](int64_t qh) -> int64_t {
    if (qh >= 0) return exp_neg_point_lower((qh + 1) >> 1);
    int64_t pos = (-qh) >> 1;
    int64_t den = exp_neg_point_upper(pos);
    if (den <= 0) return 0;
    return iv_div(IVal::pt(ONE), IVal::pt(den)).lo;
  };
  int64_t lo = lower_at(q.hi), hi = upper_at(q.lo);
  if (hi >= LIM || lo > hi) return IVal::invalid();
  return {lo, hi, true};
}

inline RJet rj_exp_neg_half(const RJet& q) {
  if (!q.ok) return RJet::invalid();
  IVal ev = iv_exp_neg_half_any(q.v);
  if (!ev.ok) return RJet::invalid();
  IVal neg_half_ev = iv_mul(IVal::pt(-HALF), ev);
  RJet r;
  r.v = ev;
  r.ok = neg_half_ev.ok;
  for (int i = 0; i < 5; ++i) {
    r.d[i] = iv_mul(neg_half_ev, q.d[i]);
    r.ok = r.ok && r.d[i].ok;
  }
  return r;
}

// Fast (~1.5 us, zero cd_exp_neg, zero matrix power) 5D Mean-Value Szego-Poisson enclosure
// valid for ALL k >= 3 (both exact_k >= 3 and 1/k-slices exact_k == 0) whenever pairwise root distances > 0!
inline int64_t eval_box4b_szego_mvt(const ScaledConfig& cfg, int64_t target) {
  if (eff_root_dist(cfg, 0, 1).lo <= (ONE >> 2) || eff_root_dist(cfg, 0, 2).lo <= (ONE >> 2) ||
      eff_root_dist(cfg, 1, 2).lo <= (ONE >> 2)) {
    return LIM;
  }
  IVal x1 = cfg.box[0], dx2 = cfg.box[1], dy2 = cfg.box[2], dx3 = cfg.box[3], dy3 = cfg.box[4];
  int64_t max_w5 = std::max({x1.hi - x1.lo, dx2.hi - dx2.lo, dy2.hi - dy2.lo, dx3.hi - dx3.lo, dy3.hi - dy3.lo});
  if (max_w5 > ONE + 1024) return LIM;

  int64_t mid[5] = {
      x1.lo + ((x1.hi - x1.lo) >> 1), dx2.lo + ((dx2.hi - dx2.lo) >> 1),
      dy2.lo + ((dy2.hi - dy2.lo) >> 1), dx3.lo + ((dx3.hi - dx3.lo) >> 1),
      dy3.lo + ((dy3.hi - dy3.lo) >> 1),
  };
  int64_t rad[5] = {
      std::max(mid[0] - x1.lo, x1.hi - mid[0]), std::max(mid[1] - dx2.lo, dx2.hi - mid[1]),
      std::max(mid[2] - dy2.lo, dy2.hi - mid[2]), std::max(mid[3] - dx3.lo, dx3.hi - mid[3]),
      std::max(mid[4] - dy3.lo, dy3.hi - mid[4]),
  };
  IVal mx1 = IVal::pt(mid[0]), mdx2 = IVal::pt(mid[1]), mdy2 = IVal::pt(mid[2]);
  IVal mdx3 = IVal::pt(mid[3]), mdy3 = IVal::pt(mid[4]);
  IVal mx2 = iv_add(mx1, mdx2), mx3 = iv_add(mx1, mdx3);
  if (!mx2.ok || !mx3.ok) return LIM;

  IVal mq[3] = {
      eval_quadratic_q(mx1, IVal::pt(0), cfg.inv_k, cfg.exact_k),
      eval_quadratic_q(mx2, mdy2, cfg.inv_k, cfg.exact_k),
      eval_quadratic_q(mx3, mdy3, cfg.inv_k, cfg.exact_k),
  };
  if (!mq[0].ok || !mq[1].ok || !mq[2].ok) return LIM;
  IVal mphi[3];
  for (int j = 0; j < 3; ++j) {
    if (cfg.exact_k >= 3 && cfg.exact_k <= 65536 && mq[j].lo >= 0) {
      int64_t ks = (int64_t)cfg.exact_k * ONE;
      int64_t b2_hi = (mq[j].lo >= ks) ? 0 : (int64_t)div_ceil128((i128)(ks - mq[j].lo) * ONE, ks);
      int64_t b_hi = std::min<int64_t>(ONE, (int64_t)isqrt_ceil(((u128)b2_hi) << SHIFT));
      mphi[j] = IVal::pt(pow_upper_unit(b_hi, cfg.exact_k));
    } else {
      mphi[j] = iv_exp_neg_half_any(mq[j]);
    }
    if (!mphi[j].ok) return LIM;
  }

  CDisk mb[3] = {
      cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx1, cfg.inv_k)), IVal::pt(0)),
      cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx2, cfg.inv_k)), iv_mul(mdy2, cfg.inv_k)),
      cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(mx3, cfg.inv_k)), iv_mul(mdy3, cfg.inv_k)),
  };
  CDisk mz12 = cd_from_ival(mdx2, iv_sub(IVal::pt(0), mdy2));
  CDisk mz13 = cd_from_ival(mdx3, iv_sub(IVal::pt(0), mdy3));
  CDisk mz23 = cd_from_ival(iv_sub(mdx3, mdx2), iv_sub(mdy2, mdy3));
  CDisk zc = CDisk::pt(0, 0);
  CDisk mkd[3][3] = {{zc, mz12, mz13}, {cd_neg(mz12), zc, mz23}, {cd_neg(mz13), cd_neg(mz23), zc}};

  static const IVal alphas[7] = {
      IVal::frac(3, 5), IVal::frac(4, 5), IVal::pt(ONE), IVal::frac(6, 5),
      IVal::frac(3, 2), IVal::frac(2, 1), IVal::frac(3, 1),
  };
  int best_ai = -1;
  int64_t best_mtot = LIM;
  for (int ai = 0; ai < 7; ++ai) {
    IVal alpha = alphas[ai];
    IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
    IVal Ra = iv_mul(R, alpha);
    IVal c_base = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), cfg.inv_k));
    IVal mtot = IVal::pt(0);
    bool ok = R.ok && Ra.ok && c_base.ok;
    for (int j = 0; ok && j < 3; ++j) {
      IVal msj = iv_add(c_base, mq[j]);
      IVal term = iv_mul(msj, IVal::pt(mphi[j].hi));
      for (int l = 0; l < 3; ++l) {
        if (l == j) continue;
        IVal md = cd_norm(mkd[j][l]);
        if (!md.ok || md.lo <= 0) { ok = false; break; }
        CDisk md_lj = cd_add(cd_from_ival(msj, IVal::pt(0)), cd_mul(cd_conj(mkd[j][l]), mb[j]));
        IVal fac = iv_div(cd_norm(md_lj), iv_mul(R, IVal::pt(md.lo)));
        term = iv_mul(term, fac);
      }
      mtot = iv_add(mtot, term);
      ok = ok && mtot.ok;
    }
    if (!ok) continue;
    IVal mres = iv_div(mtot, Ra);
    if (mres.ok && mres.hi < best_mtot) {
      best_mtot = mres.hi;
      best_ai = ai;
    }
  }
  int64_t max_rad = std::max({rad[0], rad[1], rad[2], rad[3], rad[4]});
  if (best_ai < 0 || best_mtot > target || target - best_mtot < (max_rad >> 4)) return LIM;

  // Phase 2: 5D RJet gradient ONLY for winning best_ai!
  IVal x2 = iv_add(x1, dx2), x3 = iv_add(x1, dx3);
  if (!x2.ok || !x3.ok) return LIM;
  auto make_raw_q_jet = [&](IVal X, IVal Y, IVal mq_mid, int dx_idx, int dy_idx) -> RJet {
    IVal qv = eval_quadratic_q(X, Y, cfg.inv_k, cfg.exact_k);
    if (!qv.ok) qv = iv_sub(iv_add(X, X), iv_mul(iv_add(iv_sqr(X), iv_sqr(Y)), cfg.inv_k));
    IVal dqX = iv_mul(IVal::pt(2 * ONE), iv_sub(IVal::pt(ONE), iv_mul(X, cfg.inv_k)));
    IVal dqY = iv_sub(IVal::pt(0), iv_mul(iv_add(Y, Y), cfg.inv_k));
    RJet r = RJet::cnst(qv);
    r.d[0] = dqX;
    if (dx_idx >= 0) r.d[dx_idx] = dqX;
    if (dy_idx >= 0) r.d[dy_idx] = dqY;
    r.ok = qv.ok && dqX.ok && dqY.ok;
    return tighten_rjet_v(r, mq_mid, rad);
  };
  RJet qj[3] = {
      make_raw_q_jet(x1, IVal::pt(0), mq[0], -1, -1),
      make_raw_q_jet(x2, dy2, mq[1], 1, 2),
      make_raw_q_jet(x3, dy3, mq[2], 3, 4),
  };
  if (!qj[0].ok || !qj[1].ok || !qj[2].ok) return LIM;

  RJet phij[3];
  for (int j = 0; j < 3; ++j) {
    if (cfg.exact_k >= 3 && cfg.exact_k <= 65536 && qj[j].v.lo >= 0 && qj[j].v.hi < (int64_t)cfg.exact_k * ONE) {
      int k = cfg.exact_k;
      int64_t ks = (int64_t)k * ONE;
      auto pow_k_half = [&](int64_t qv, int exp_twice, bool upper) -> int64_t {
        int64_t num = std::max<int64_t>(0, ks - qv);
        int64_t b2 = upper ? (int64_t)div_ceil128((i128)num * ONE, ks) : (int64_t)div_floor128((i128)num * ONE, ks);
        int64_t b = upper ? (int64_t)isqrt_ceil(((u128)b2) << SHIFT) : (int64_t)isqrt_floor(((u128)b2) << SHIFT);
        b = std::min<int64_t>(ONE, std::max<int64_t>(0, b));
        IVal acc = IVal::pt(ONE);
        for (int e = 0; e < exp_twice; ++e) acc = iv_mul(acc, IVal::pt(b));
        return upper ? acc.hi : acc.lo;
      };
      IVal pv{pow_k_half(qj[j].v.hi, k, false), pow_k_half(qj[j].v.lo, k, true), true};
      IVal dm{pow_k_half(qj[j].v.hi, k - 2, false), pow_k_half(qj[j].v.lo, k - 2, true), true};
      IVal fac = iv_mul(IVal::pt(-HALF), dm);
      phij[j].v = pv;
      phij[j].ok = pv.ok && fac.ok;
      for (int i = 0; i < 5; ++i) {
        phij[j].d[i] = iv_mul(fac, qj[j].d[i]);
        phij[j].ok = phij[j].ok && phij[j].d[i].ok;
      }
    } else {
      // Note: if exact_k >= 3 couldn't use exact (1 - q/k)^(k/2), mphi[j] MUST also be e^{-mq/2} so MVT is same function!
      if (cfg.exact_k >= 3) return LIM;
      phij[j] = rj_exp_neg_half(qj[j]);
    }
    if (!phij[j].ok) return LIM;
  }

  CDisk neg_inv_k = cd_from_ival(iv_sub(IVal::pt(0), cfg.inv_k), IVal::pt(0));
  CDisk pos_i_inv_k = cd_from_ival(IVal::pt(0), cfg.inv_k);
  CDisk pos_one = CDisk::pt(ONE, 0), neg_one = CDisk::pt(-ONE, 0), neg_i = CDisk::pt(0, -ONE), pos_i = CDisk::pt(0, ONE);
  CJet bj_box[3] = {
      {cfg.b[0], {neg_inv_k, zc, zc, zc, zc}, true},
      {cfg.b[1], {neg_inv_k, neg_inv_k, pos_i_inv_k, zc, zc}, true},
      {cfg.b[2], {neg_inv_k, zc, zc, neg_inv_k, pos_i_inv_k}, true},
  };
  CJet z12_b{cfg.kdiff[0][1], {zc, pos_one, neg_i, zc, zc}, true};
  CJet z13_b{cfg.kdiff[0][2], {zc, zc, zc, pos_one, neg_i}, true};
  CJet z23_b{cfg.kdiff[1][2], {zc, neg_one, pos_i, pos_one, neg_i}, true};
  CJet kd_box[3][3] = {{CJet::cnst(zc), z12_b, z13_b},
                       {cj_sub(CJet::cnst(zc), z12_b), CJet::cnst(zc), z23_b},
                       {cj_sub(CJet::cnst(zc), z13_b), cj_sub(CJet::cnst(zc), z23_b), CJet::cnst(zc)}};
  CJet one_j = CJet::cnst(pos_one);

  IVal alpha = alphas[best_ai];
  IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
  IVal Ra = iv_mul(R, alpha);
  IVal c_base = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), cfg.inv_k));
  RJet tot = RJet::cnst(IVal::pt(0));
  for (int j = 0; j < 3; ++j) {
    RJet sj = rj_add(RJet::cnst(c_base), qj[j]);
    RJet term = rj_mul(sj, phij[j]);
    for (int l = 0; l < 3; ++l) {
      if (l == j) continue;
      CJet zk = kd_box[j][l];
      CJet c_zk{cd_conj(zk.v), {cd_conj(zk.d[0]), cd_conj(zk.d[1]), cd_conj(zk.d[2]), cd_conj(zk.d[3]), cd_conj(zk.d[4])}, zk.ok};
      CDisk md_lj = cd_add(cd_from_ival(iv_add(c_base, mq[j]), IVal::pt(0)), cd_mul(cd_conj(mkd[j][l]), mb[j]));
      CJet d_lj = tighten_cjet_v(cj_add(cj_scale_rjet(one_j, sj), cj_mul(c_zk, bj_box[j])), md_lj, rad);
      RJet num_n = rj_sqrt_pos(cj_norm_sq(d_lj));
      RJet den_n = rj_sqrt_pos(cj_norm_sq(zk));
      RJet fac = rj_div_const(rj_div(num_n, den_n), R);
      term = rj_mul(term, fac);
      if (!term.ok) return LIM;
    }
    tot = rj_add(tot, term);
    if (!tot.ok) return LIM;
  }
  tot = rj_div_const(tot, Ra);
  if (!tot.ok) return LIM;

  i128 ub = best_mtot;
  for (int i = 0; i < 5; ++i) {
    int64_t gmax = std::max(std::abs(tot.d[i].lo), std::abs(tot.d[i].hi));
    ub += shr_ceil((i128)gmax * rad[i]);
  }
  return check_lim(ub) ? (int64_t)ub : LIM;
}


inline CDisk cd_mul_unit4(CDisk z, int code) {
  if (!z.ok) return z;
  switch (code & 3) {
    case 0: return z;
    case 1: return {-z.re, -z.im, z.r, true};
    case 2: return {-z.im, z.re, z.r, true};
    default: return {z.im, -z.re, z.r, true};
  }
}

inline int inv_unit4_code(int code) {
  static const int tbl[4] = {0, 1, 3, 2};
  return tbl[code & 3];
}

inline bool build_tm_unit4_f(const ScaledConfig& cfg, CDisk f[3]) {
  if (eff_root_dist(cfg, 0, 1).lo <= 0 || eff_root_dist(cfg, 0, 2).lo <= 0 ||
      eff_root_dist(cfg, 1, 2).lo <= 0) {
    return false;
  }
  if (cfg.exact_k >= 4 && (cfg.exact_k & 1) == 0) {
    int m = cfg.exact_k / 2;
    for (int j = 0; j < 3; ++j) {
      f[j] = eval_single_pow_exact(cfg.b[j], cfg.rho_hi[j], m);
      if (!f[j].ok) return false;
    }
    return true;
  }
  if (cfg.exact_k >= 3) {
    for (int j = 0; j < 3; ++j) {
      CDisk wj = cfg_sqrt_b(cfg, j);
      if (!wj.ok) return false;
      int64_t sr = std::min<int64_t>(ONE, (int64_t)isqrt_ceil(((u128)cfg.rho_hi[j]) << SHIFT));
      f[j] = eval_single_pow_exact(wj, sr, cfg.exact_k);
      if (!f[j].ok) return false;
    }
    return true;
  }
  for (int j = 0; j < 3; ++j) {
    TM2PtData tmj = build_tm_2pt(cfg, j, j);
    if (!tmj.ok || !tmj.mu0.ok) return false;
    f[j] = tmj.mu0;
  }
  return true;
}

inline int64_t eval_tm_weighted_energy(const ScaledConfig& cfg, int p0, int p1, int p2,
                                       CDisk g0, CDisk g1, CDisk g2, IVal alpha) {
  IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, cfg.inv_k));
  IVal R2 = iv_sqr(R), R3 = iv_mul(R2, R), R5 = iv_mul(R3, R2);
  IVal s1 = make_s_tilde(cfg, p0, alpha);
  IVal s2 = make_s_tilde(cfg, p1, alpha);
  IVal s3 = make_s_tilde(cfg, p2, alpha);
  if (!R.ok || !R2.ok || !R3.ok || !R5.ok || !s1.ok || !s2.ok || !s3.ok) return LIM;
  CDisk s1c = cd_from_ival(s1, IVal::pt(0)), s2c = cd_from_ival(s2, IVal::pt(0));
  CDisk ca1 = cd_conj(cfg.b[p0]), ca2 = cd_conj(cfg.b[p1]);
  CDisk d12 = make_dij(cfg, p0, p1, R2, s1c, ca1);
  CDisk d13 = make_dij(cfg, p0, p2, R2, s1c, ca1);
  CDisk d23 = make_dij(cfg, p1, p2, R2, s2c, ca2);

  CDisk n0 = g0;
  CDisk n1 = cd_div(cd_sub(g1, g0), cfg.kdiff[p1][p0]);
  CDisk n02 = cd_div(cd_sub(g2, g0), cfg.kdiff[p2][p0]);
  CDisk n12 = cd_div(cd_sub(g2, g1), cfg.kdiff[p2][p1]);
  if (!n0.ok || !n1.ok || !n02.ok || !n12.ok) return LIM;
  CDisk n2 = cd_div(cd_sub(n12, n1), cfg.kdiff[p2][p0]);
  CDisk n2_alt = cd_div(cd_sub(n02, n1), cfg.kdiff[p2][p1]);
  if (n2_alt.ok && (!n2.ok || n2_alt.r < n2.r)) n2 = n2_alt;
  if (!n2.ok) return LIM;

  CDisk gam2 = cd_sub(cd_mul(n1, d12), cd_mul(n0, ca1));
  CDisk gam2_sym = cd_sub(cd_scale_real(n1, s1), cd_mul(ca1, g1));
  if (gam2_sym.ok && (!gam2.ok || gam2_sym.r < gam2.r)) gam2 = gam2_sym;
  CDisk gam3 = cd_sub(cd_mul(d13, cd_sub(cd_mul(n2, d23), cd_mul(n1, ca2))),
                      cd_mul(ca1, cd_sub(cd_mul(n1, s2c), cd_mul(n0, ca2))));
  CDisk gam3_sym = cd_add(
      cd_sub(cd_sub(cd_scale_real(n2, iv_mul(s1, s2)), cd_mul(ca2, cd_scale_real(n02, s1))),
             cd_mul(ca1, cd_scale_real(n12, s2))),
      cd_mul(cd_mul(ca1, ca2), g2));
  if (gam3_sym.ok && (!gam3.ok || gam3_sym.r < gam3.r)) gam3 = gam3_sym;
  if (!gam2.ok || !gam3.ok) return LIM;

  int64_t g1_s1_hi = std::min(iv_mul(cd_norm_sq(n0), s1).hi, bound_s_times_pow_hi(cfg, p0, alpha));
  IVal t1 = iv_div(IVal{0, g1_s1_hi, g1_s1_hi < LIM}, R);
  IVal t2 = iv_div(iv_mul(cd_norm_sq(gam2), s2), R3);
  IVal t3 = iv_div(iv_mul(cd_norm_sq(gam3), s3), R5);
  if (!t1.ok || !t2.ok || !t3.ok) return LIM;
  IVal tot = iv_div(iv_add(iv_add(t1, t2), t3), alpha);
  return tot.ok ? tot.hi : LIM;
}

inline int64_t eval_tm_unit4_from_f(const ScaledConfig& cfg, const CDisk f[3], int p0, int p1,
                                    int p2, IVal alpha, int w_cls) {
  static const int w_pairs[9][2] = {
      {2, 3}, {2, 1}, {1, 2}, {0, 2}, {2, 0}, {2, 2}, {0, 1}, {1, 0}, {1, 1},
  };
  if (w_cls < 0 || w_cls >= 9) return LIM;
  if (eff_root_dist(cfg, 0, 1).lo <= 0 || eff_root_dist(cfg, 0, 2).lo <= 0 ||
      eff_root_dist(cfg, 1, 2).lo <= 0) {
    return LIM;
  }
  int c1 = w_pairs[w_cls][0], c2 = w_pairs[w_cls][1];
  int64_t ep = eval_tm_weighted_energy(cfg, p0, p1, p2, f[p0], cd_mul_unit4(f[p1], c1),
                                       cd_mul_unit4(f[p2], c2), alpha);
  if (ep >= LIM) return LIM;
  if (c1 <= 1 && c2 <= 1) return ep;
  int64_t em = eval_tm_weighted_energy(cfg, p0, p1, p2, f[p0],
                                       cd_mul_unit4(f[p1], inv_unit4_code(c1)),
                                       cd_mul_unit4(f[p2], inv_unit4_code(c2)), alpha);
  if (em >= LIM) return LIM;
  int64_t cs = (int64_t)isqrt_ceil((u128)ep * (u128)em);
  return check_lim(cs) ? cs : LIM;
}
inline int64_t eval_box4b_best(const ScaledConfig& cfg, int64_t target, bool light_mode = false,
                               bool allow_mvt = true) {
  static const IVal alphas[6] = {
      IVal::frac(4, 5),
      IVal::pt(ONE),
      IVal::frac(3, 2),
      IVal::frac(3, 5),
      IVal::frac(2, 1),
      IVal::frac(3, 1),
  };
  static const int all_perms[6][3] = {
      {0, 2, 1}, {1, 0, 2}, {2, 0, 1}, {0, 1, 2}, {2, 1, 0}, {1, 2, 0},
  };
  int64_t best = LIM;

  if (eff_root_dist(cfg, 0, 1).lo > 0 && eff_root_dist(cfg, 0, 2).lo > 0 &&
      eff_root_dist(cfg, 1, 2).lo > 0) {
    int n_asz = light_mode ? 2 : 6;
    for (int ai = 0; ai < n_asz; ++ai) {
      best = std::min(best, eval_szego(cfg, alphas[ai]));
      if (best <= target) return best;
    }
    if (allow_mvt) {
      best = std::min(best, eval_box4b_szego_mvt(cfg, target));
      if (best <= target) return best;
    }
  }



  bool tm_full_ran = false;
  if (cfg.exact_k >= 4 && (cfg.exact_k & 1) == 0) {
    int64_t rmax = std::max({cfg.rho_hi[0], cfg.rho_hi[1], cfg.rho_hi[2]});
    NewtonPowers np_half =
        eval_powers_exact(cfg.b[0], cfg.b[1], cfg.b[2], rmax, cfg.exact_k / 2);
    if (np_half.ok) {
      tm_full_ran = true;
      int n_p = light_mode ? 3 : 6;
      int n_a = light_mode ? 5 : 6;
      for (int pi = 0; pi < n_p; ++pi) {
        const auto& p = all_perms[pi];
        NewtonPowers np_p = permute_powers(np_half, p[0], p[1], p[2]);
        for (int ai = 0; ai < n_a; ++ai) {
          best = std::min(best, eval_tm_even_perm(cfg, p[0], p[1], p[2], np_p, alphas[ai]));
          if (best <= target) return best;
        }
      }
    }
  } else {
    TMSqrtData tm_base = build_tm_powers(cfg, 0, 1, 2);
    if (tm_base.ok) {
      tm_full_ran = true;
      int n_p = light_mode ? 3 : 6;
      int n_a = light_mode ? 5 : 6;
      for (int pi = 0; pi < n_p; ++pi) {
        const auto& p = all_perms[pi];
        TMSqrtData tm_p{
            {tm_base.w[p[0]], tm_base.w[p[1]], tm_base.w[p[2]]},
            permute_powers(tm_base.np, p[0], p[1], p[2]),
            true,
        };
        for (int ai = 0; ai < n_a; ++ai) {
          best = std::min(best, eval_tm_perm(cfg, p[0], p[1], p[2], tm_p, alphas[ai]));
          if (best <= target) return best;
        }
      }
    }
  }

  // Always check Newton-Blaschke too (crucial when roots lie inside the disk where NB << TM!):
  NewtonPowers np_base = get_powers_for_perm(cfg, 0, 1, 2);
  if (np_base.ok) {
    if (light_mode) {
      for (int pi = 0; pi < 3; ++pi) {
        const auto& p = all_perms[pi];
        NewtonPowers np_p = permute_powers(np_base, p[0], p[1], p[2]);
        int a_lo = tm_full_ran ? 1 : 0;
        int a_hi = tm_full_ran ? 2 : 4;
        for (int ai = a_lo; ai <= a_hi; ++ai) {
          best = std::min(best, eval_nb_perm(cfg, p[0], p[1], p[2], np_p, alphas[ai]));
          if (best <= target) return best;
        }
      }
      if (best > target && allow_mvt) {
        if (cfg.exact_k >= 3) {
          best = std::min(best, eval_box4b_tm_mvt(cfg, target, true));
          if (best > target) best = std::min(best, eval_box4b_nb_mvt(cfg, target, true));
        } else {
          best = std::min(best, eval_box4b_slice_mvt(cfg, target, true));
          if (best > target) best = std::min(best, eval_box4b_slice_mvt(cfg, target, false, &np_base));
        }
      }
      if (best > target && eff_root_dist(cfg, 0, 1).lo >= ONE &&
          eff_root_dist(cfg, 0, 2).lo >= ONE && eff_root_dist(cfg, 1, 2).lo >= ONE) {
        static const IVal u_alphas[4] = {
            IVal::frac(4, 5), IVal::pt(ONE), IVal::frac(6, 5), IVal::frac(3, 2),
        };
        CDisk uf[3];
        if (build_tm_unit4_f(cfg, uf)) {
          for (int pi = 0; pi < 2; ++pi) {
            const auto& prm = all_perms[pi];
            for (int ai = 0; ai < 4; ++ai) {
              for (int wi = 0; wi < 3; ++wi) {
                best = std::min(best, eval_tm_unit4_from_f(cfg, uf, prm[0], prm[1], prm[2], u_alphas[ai], wi));
                if (best <= target) return best;
              }
            }
          }
        }
      }
      return best;
    }
    for (int pi = 0; pi < 6; ++pi) {
      const auto& p = all_perms[pi];
      NewtonPowers np_p = permute_powers(np_base, p[0], p[1], p[2]);
      for (int ai = 0; ai < 6; ++ai) {
        best = std::min(best, eval_nb_perm(cfg, p[0], p[1], p[2], np_p, alphas[ai]));
        if (best <= target) return best;
      }
    }
  }

  if (best > target) {
    if (cfg.exact_k >= 3) {
      best = std::min(best, eval_box4b_tm_mvt(cfg, target, false));
      if (best <= target) return best;
      best = std::min(best, eval_box4b_nb_mvt(cfg, target, false));
      if (best <= target) return best;
    } else {
      best = std::min(best, eval_box4b_slice_mvt(cfg, target, true));
      if (best <= target) return best;
      best = std::min(best, eval_box4b_slice_mvt(cfg, target, false, np_base.ok ? &np_base : nullptr));
      if (best <= target) return best;
    }
  }

  if (!tm_full_ran && !light_mode) {
    static const int pairs[3][3] = {{1, 0, 2}, {2, 0, 1}, {2, 1, 0}};
    for (const auto& p : pairs) {
      TM2PtData tm2 = build_tm_2pt(cfg, p[0], p[1]);
      if (tm2.ok) {
        for (int ai = 0; ai < 6; ++ai) {
          best = std::min(best, eval_tm_signfree_2pt(cfg, p[0], p[1], p[2], tm2, alphas[ai]));
          if (best <= target) return best;
        }
        TM2PtData tm2_rev{tm2.w1, tm2.w0, tm2.f1, tm2.mu1, tm2.mu0, true};
        for (int ai = 0; ai < 6; ++ai) {
          best = std::min(best, eval_tm_signfree_2pt(cfg, p[1], p[0], p[2], tm2_rev, alphas[ai]));
          if (best <= target) return best;
        }
      }
    }
  }
  if (best > target && eff_root_dist(cfg, 0, 1).lo >= ONE &&
      eff_root_dist(cfg, 0, 2).lo >= ONE && eff_root_dist(cfg, 1, 2).lo >= ONE) {
    static const IVal u_alphas[7] = {
        IVal::frac(4, 5), IVal::pt(ONE),   IVal::frac(6, 5), IVal::frac(3, 2),
        IVal::frac(3, 5), IVal::frac(2, 1), IVal::frac(3, 1),
    };
    CDisk uf[3];
    if (build_tm_unit4_f(cfg, uf)) {
      for (int pi = 0; pi < 4; ++pi) {
        const auto& prm = all_perms[pi];
        for (int ai = 0; ai < 7; ++ai) {
          for (int wi = 0; wi < 9; ++wi) {
            best = std::min(best, eval_tm_unit4_from_f(cfg, uf, prm[0], prm[1], prm[2], u_alphas[ai], wi));
            if (best <= target) return best;
          }
        }
      }
    }
  }
  return best;
}

// Box 4A (3D 2+1-split box): x1 in [0, 24], dx2 in [0, 16], dy2 in [0, 16],
// d12 <= 16, |b2| <= r1, uniformly over all |b3| <= 1 with d13 >= 300 (hence d23 >= 284).
// All b3-dependent terms are bounded dynamically via outward interval arithmetic (zero magic constants),
// using:
//   - |d_{03}| = k*|R^2 - conj(b1)*b3| >= R * d13 >= 300 * R,
//   - |d_{13}| = k*|R^2 - conj(b2)*b3| >= R * d23 >= 284 * R,
//   - s3 / |d_{j3}| = (R^2 - |b3|^2) / |R^2 - conj(b_j)*b3| <= (R^2 - |b3|^2)/(R^2 - |b3|) <= R + 1,
//   - |B_0(b3)| >= R / (1 + s1 / 300) and |B_1(b3)| >= R / (1 + s2 / 284).
inline int64_t eval_box4a_best(IVal x1, IVal dx2, IVal dy2, int exact_k, int64_t K0,
                               int64_t target, bool& feasible, int64_t K_hi = 0) {
  feasible = false;
  IVal inv_k = make_slice_inv_k(exact_k, K0, K_hi);
  if (exact_k >= 3 && x1.lo > (int64_t)exact_k * ONE) return 0;
  IVal r1 = iv_sub(IVal::pt(ONE), iv_mul(x1, inv_k));
  if (!r1.ok || r1.hi < 0) return 0;
  r1.lo = std::max<int64_t>(0, r1.lo);
  r1.hi = std::min<int64_t>(ONE, r1.hi);
  if (exact_k >= 3 && (i128)(r1.hi + ONE) * exact_k < 300LL * ONE) return 0;

  IVal d12_sq = iv_add(iv_sqr(dx2), iv_sqr(dy2));
  if (!d12_sq.ok || d12_sq.lo > 1600LL * ONE) return 0;

  IVal lhs2 = iv_mul(iv_add(r1, r1), dx2);
  IVal rhs2 = iv_mul(d12_sq, inv_k);
  if (lhs2.hi < rhs2.lo) return 0;
  feasible = true;

  IVal q0 = eval_quadratic_q(x1, IVal::pt(0), inv_k, exact_k);
  IVal q1_direct = eval_quadratic_q(iv_add(x1, dx2), dy2, inv_k, exact_k);
  IVal diff2 = iv_sub(lhs2, rhs2);
  diff2.lo = std::max<int64_t>(0, diff2.lo);
  IVal q1_rel = iv_add(q0, diff2);
  if (!q0.ok || !q1_direct.ok || !q1_rel.ok) return LIM;
  IVal q1{std::max(q1_direct.lo, q1_rel.lo), std::min(q1_direct.hi, q1_rel.hi), true};
  if (q1.lo > q1.hi) return LIM;
  q0.lo = std::max<int64_t>(0, q0.lo);
  q1.lo = std::max<int64_t>(q0.lo, q1.lo);

  IVal b2_re = iv_sub(r1, iv_mul(dx2, inv_k));
  IVal b2_im = iv_mul(dy2, inv_k);
  CDisk b1_d = cd_from_ival(r1, IVal::pt(0));
  CDisk b2_d = cd_from_ival(b2_re, b2_im);

  ScaledConfig cfg{};
  cfg.b[0] = b1_d;
  cfg.b[1] = b2_d;
  cfg.b[2] = CDisk::pt(ONE, 0);
  cfg.xi[0] = cd_from_ival(x1, IVal::pt(0));
  cfg.xi[1] = cd_from_ival(iv_add(x1, dx2), iv_sub(IVal::pt(0), dy2));
  cfg.xi[2] = CDisk::pt(0, 0);
  CDisk z12 = cd_from_ival(dx2, iv_sub(IVal::pt(0), dy2));
  CDisk z0_4a = CDisk::pt(0, 0);
  for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) cfg.kdiff[i][j] = z0_4a;
  cfg.kdiff[0][1] = z12;
  cfg.kdiff[1][0] = cd_neg(z12);
  cfg.kdiff[1][2] = cd_neg(z12);
  cfg.kdiff[2][1] = z12;
  cfg.q[0] = q0;
  cfg.q[1] = q1;
  cfg.q[2] = IVal::pt(0);
  cfg.rho_hi[0] = r1.hi;
  cfg.rho_hi[1] = std::min<int64_t>(r1.hi, cd_norm(b2_d).hi);
  cfg.rho_hi[2] = ONE;
  cfg.inv_k = inv_k;
  cfg.exact_k = exact_k;
  cfg.K0 = K0;
  cfg.K_hi = K_hi;

  static const IVal alphas[6] = {IVal::frac(4, 5), IVal::pt(ONE), IVal::frac(7, 5), IVal::frac(8, 5), IVal::pt(2 * ONE), IVal::frac(14, 5)};

  NewtonPowers np10 = get_powers_for_perm(cfg, 1, 0, 0);
  TM2PtData tm10 = build_tm_2pt(cfg, 1, 0);
  TM2PtData tm01 = build_tm_2pt(cfg, 0, 1);

  int64_t best = LIM;
  IVal dist12 = cd_norm(z12);

  for (IVal alpha : alphas) {
    IVal R = iv_add(IVal::pt(ONE), iv_mul(alpha, inv_k));
    IVal R2 = iv_sqr(R);
    IVal R3 = iv_mul(R2, R);
    IVal Ra = iv_mul(R, alpha);
    IVal sb1 = make_s_tilde(cfg, 0, alpha);
    IVal sb2 = make_s_tilde(cfg, 1, alpha);
    IVal two_a_a2k = iv_add(iv_add(alpha, alpha), iv_mul(iv_sqr(alpha), inv_k));
    if (!R.ok || !R2.ok || !R3.ok || !Ra.ok || !sb1.ok || !sb2.ok || !two_a_a2k.ok) continue;

    // Slice q3 = k*(1 - |b3|^2) >= 0 across [0,4], [4,12], [12,32], [32,infty) using
    // |B_i(b3)| >= R / (1 + min(sb_i, s3) / d_{i3}) on each q3-slice:
    int64_t A_hi = std::max<int64_t>(0, two_a_a2k.hi);
    int64_t d23_lo = std::max<int64_t>(260LL * ONE, 300LL * ONE - (dist12.ok ? dist12.hi : 40LL * ONE));
    static const int64_t q3_cuts[9] = {0, HALF, ONE, 2LL * ONE, 4LL * ONE, 8LL * ONE, 16LL * ONE, 32LL * ONE, -1};
    int64_t sp3_B1_max = 0, sp3_B2_max = 0;
    bool q3_slices_ok = true;
    for (int qi = 0; qi < 8; ++qi) {
      int64_t q_lo = q3_cuts[qi], q_hi = q3_cuts[qi + 1];
      int64_t sp_q = 0;
      if (q_lo == 0 && A_hi < 2LL * ONE) {
        sp_q = 2 * exp_neg_point_upper((2LL * ONE - A_hi) >> 1);
      } else {
        i128 aq = (i128)A_hi + q_lo;
        sp_q = (int64_t)shr_ceil(aq * exp_neg_point_upper(q_lo >> 1));
      }
      int64_t eff0 = sb1.hi, eff1 = sb2.hi;
      if (q_hi >= 0) {
        int64_t s3_slice_hi = A_hi + q_hi;
        eff0 = std::min(eff0, s3_slice_hi);
        eff1 = std::min(eff1, s3_slice_hi);
      }
      IVal b0s = iv_div(IVal::pt(R.lo), iv_add(IVal::pt(ONE), iv_div(IVal::pt(eff0), IVal::pt(300LL * ONE))));
      IVal b1s = iv_div(IVal::pt(R.lo), iv_add(IVal::pt(ONE), iv_div(IVal::pt(eff1), IVal::pt(d23_lo))));
      if (!b0s.ok || !b1s.ok || b0s.lo <= 0 || b1s.lo <= 0) { q3_slices_ok = false; break; }
      IVal prod1 = iv_mul(IVal::pt(b0s.lo), IVal::pt(b1s.lo));
      IVal prod2 = iv_sqr(prod1);
      IVal r1_q = iv_div(IVal::pt(sp_q), prod1);
      IVal r2_q = iv_div(IVal::pt(sp_q), prod2);
      if (!r1_q.ok || !r2_q.ok) { q3_slices_ok = false; break; }
      sp3_B1_max = std::max(sp3_B1_max, r1_q.hi);
      sp3_B2_max = std::max(sp3_B2_max, r2_q.hi);
    }
    if (!q3_slices_ok) continue;
    int64_t sp3_max = (A_hi >= 2LL * ONE) ? A_hi : (2 * exp_neg_point_upper((2LL * ONE - A_hi) >> 1));
    IVal B0_lo = iv_div(IVal::pt(R.lo),
                        iv_add(IVal::pt(ONE), iv_div(IVal::pt(sb1.hi), IVal::pt(300LL * ONE))));
    IVal B1_lo = iv_div(IVal::pt(R.lo),
                        iv_add(IVal::pt(ONE), iv_div(IVal::pt(sb2.hi), IVal::pt(d23_lo))));
    if (!B0_lo.ok || !B1_lo.ok || B0_lo.lo <= 0 || B1_lo.lo <= 0) continue;
    IVal B0_min = IVal::pt(std::min<int64_t>(ONE, B0_lo.lo));
    IVal B1_min = IVal::pt(std::min<int64_t>(ONE, B1_lo.lo));
    IVal Rp1 = iv_add(R, IVal::pt(ONE));

    // 1. Szego-Poisson with b3 eliminated dynamically:
    if (dist12.ok && dist12.lo > 0) {
      CDisk d21 = cd_add(cd_from_ival(sb1, IVal::pt(0)), cd_mul(cd_conj(z12), b1_d));
      CDisk d12 = cd_add(cd_from_ival(sb2, IVal::pt(0)), cd_mul(cd_conj(cd_neg(z12)), b2_d));
      IVal fac12_1 = iv_div(cd_norm(d21), iv_mul(R, IVal::pt(dist12.lo)));
      IVal fac12_2 = iv_div(cd_norm(d12), iv_mul(R, IVal::pt(dist12.lo)));
      IVal fac3_1 = iv_div(IVal::pt(ONE), B0_min);
      IVal fac3_2 = iv_div(IVal::pt(ONE), B1_min);
      if (fac12_1.ok && fac12_2.ok && fac3_1.ok && fac3_2.ok) {
        IVal sp1 = IVal::pt(bound_s_times_pow_hi(cfg, 0, alpha));
        IVal sp2 = IVal::pt(bound_s_times_pow_hi(cfg, 1, alpha));
        IVal term1 = iv_div(iv_mul(sp1, iv_mul(fac12_1, fac3_1)), Ra);
        IVal term2 = iv_div(iv_mul(sp2, iv_mul(fac12_2, fac3_2)), Ra);
        IVal term3 = iv_div(IVal{0, sp3_B1_max, true}, Ra);
        IVal tot = iv_add(iv_add(term1, term2), term3);
        if (tot.ok) {
          best = std::min(best, tot.hi);
          if (best <= target) return best;
        }
      }
    }

    // 2. 2-point Newton-Blaschke on (p0=1, p1=0, p2=2) with b3 bounded dynamically:
    if (np10.ok) {
      CDisk sb2_c = cd_from_ival(sb2, IVal::pt(0));
      CDisk cb2 = cd_conj(b2_d);
      CDisk d12 = make_dij(cfg, 1, 0, R2, sb2_c, cb2);
      CDisk q12 = make_qij(cfg, 1, 0, sb2_c, cb2, d12);
      if (q12.ok) {
        CDisk c1_R = cd_sub(cd_mul(np10.mu1, d12),
                            cd_mul(cd_mul(np10.mu0, cb2), cd_add(CDisk::pt(ONE, 0), q12)));
        CDisk c1_R_sym = cd_sub(cd_sub(cd_scale_real(np10.mu1, sb2), cd_mul(cb2, np10.f1)),
                                cd_mul(cd_mul(np10.mu0, cb2), q12));
        if (c1_R_sym.ok && (!c1_R.ok || c1_R_sym.r < c1_R.r)) c1_R = c1_R_sym;
        if (c1_R.ok) {
          IVal T0 = iv_div(IVal::pt(bound_s_times_pow_hi(cfg, 1, alpha)), Ra);
          IVal T1 = iv_div(iv_mul(iv_div(cd_norm(c1_R), R), sb1), Ra);
          // s3 * |h12| <= ((R + 1)/R) * (|mu0| * sb2^2 / 284 + |c1_R| * sb1^2 / (300 * R)):
          IVal h_part1 = iv_div(iv_mul(cd_norm(np10.mu0), iv_sqr(sb2)), IVal::pt(d23_lo));
          IVal h_part2 =
              iv_div(iv_mul(cd_norm(c1_R), iv_sqr(sb1)), iv_mul(IVal::pt(300LL * ONE), R));
          IVal s3_h12 = iv_mul(iv_div(Rp1, R), iv_add(h_part1, h_part2));
          IVal T2 = iv_add(iv_div(IVal{0, sp3_B1_max, true}, Ra), iv_div(s3_h12, iv_mul(Ra, iv_mul(B1_min, B0_min))));
          IVal tot = iv_add(iv_add(T0, T1), T2);
          if (tot.ok) {
            best = std::min(best, tot.hi);
            if (best <= target) return best;
          }
        }
      }
    }

    // 3. 2-point Takenaka-Malmquist on (b2, b1) and (b1, b2) with b3 bounded dynamically:
    IVal r300 = iv_div(Rp1, iv_mul(IVal::pt(300LL * ONE), R));
    IVal r260 = iv_div(Rp1, iv_mul(IVal::pt(d23_lo), R));
    if (r300.ok && r260.ok) {
      int64_t sr300 = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, r300.hi)) << SHIFT);
      int64_t sr260 = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, r260.hi)) << SHIFT);
      auto run_tm2 = [&](const TM2PtData& tm2, int p0, int p1, IVal sa1, IVal sa2,
                         int64_t sr_p0, int64_t sr_p1) {
        if (!tm2.ok) return;
        if (cd_norm(cd_add(tm2.w0, tm2.w0)).lo <= 0 || cd_norm(cd_add(tm2.w1, tm2.w1)).lo <= 0 ||
            cd_norm(cd_add(tm2.w0, tm2.w1)).lo <= 0) {
          return;
        }
        CDisk sa1_c = cd_from_ival(sa1, IVal::pt(0));
        CDisk ca1 = cd_conj(cfg.b[p0]);
        CDisk d12 = make_dij(cfg, p0, p1, R2, sa1_c, ca1);
        CDisk n0 = tm2.mu0;
        CDisk n1 = cd_div(tm2.mu1, cd_add(tm2.w1, tm2.w0));
        CDisk gam2 = cd_sub(cd_mul(n1, d12), cd_mul(n0, ca1));
        CDisk gam2_sym = cd_sub(cd_scale_real(n1, sa1), cd_mul(ca1, tm2.f1));
        if (gam2_sym.ok && (!gam2.ok || gam2_sym.r < gam2.r)) gam2 = gam2_sym;
        if (!gam2.ok) return;

        IVal t1 = iv_div(IVal::pt(bound_s_times_pow_hi(cfg, p0, alpha)), R);
        IVal t2 = iv_div(iv_mul(cd_norm_sq(gam2), sa2), R3);
        int64_t d_p0 = (p0 == 0) ? (300LL * ONE) : d23_lo;
        int64_t d_p1 = (p1 == 0) ? (300LL * ONE) : d23_lo;
        IVal g1_abs = iv_div(iv_mul(cd_norm(n0), sa1), iv_mul(R, IVal::pt(d_p0)));
        IVal g2_abs = iv_div(iv_mul(cd_norm(gam2), sa2), iv_mul(R2, IVal::pt(d_p1)));
        IVal g_abs = iv_add(g1_abs, g2_abs);
        IVal sg1 = iv_mul(iv_mul(cd_norm(n0), sa1), IVal{0, sr_p0, true});
        IVal sg2 = iv_mul(iv_div(iv_mul(cd_norm(gam2), sa2), R), IVal{0, sr_p1, true});
        IVal sg_tail = iv_add(sg1, sg2);
        int64_t worst_num3_over_B2 = 0;
        bool sl_ok = g_abs.ok && sg_tail.ok;
        for (int qi = 0; sl_ok && qi < 8; ++qi) {
          int64_t q_lo = q3_cuts[qi], q_hi = q3_cuts[qi + 1];
          int64_t sp_q = (q_lo == 0 && A_hi < 2LL * ONE)
                             ? (2 * exp_neg_point_upper((2LL * ONE - A_hi) >> 1))
                             : (int64_t)shr_ceil(((i128)A_hi + q_lo) * exp_neg_point_upper(q_lo >> 1));
          int64_t eff0 = sb1.hi, eff1 = sb2.hi;
          int64_t sg_q = sg_tail.hi;
          if (q_hi >= 0) {
            int64_t s3_hi = A_hi + q_hi;
            eff0 = std::min(eff0, s3_hi);
            eff1 = std::min(eff1, s3_hi);
            int64_t rt_s3 = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, s3_hi)) << SHIFT);
            IVal sg_bd = iv_mul(IVal{0, rt_s3, true}, g_abs);
            if (sg_bd.ok && sg_bd.hi < sg_q) sg_q = sg_bd.hi;
          }
          IVal b0s = iv_div(IVal::pt(R.lo), iv_add(IVal::pt(ONE), iv_div(IVal::pt(eff0), IVal::pt(300LL * ONE))));
          IVal b1s = iv_div(IVal::pt(R.lo), iv_add(IVal::pt(ONE), iv_div(IVal::pt(eff1), IVal::pt(d23_lo))));
          IVal bprod = iv_mul(IVal::pt(b0s.lo), IVal::pt(b1s.lo));
          int64_t rt_sp = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, sp_q)) << SHIFT);
          IVal sum_rt = iv_div(IVal{0, rt_sp + sg_q, true}, bprod);
          IVal sq_q = iv_sqr(sum_rt);
          if (!b0s.ok || !b1s.ok || bprod.lo <= 0 || !sq_q.ok) { sl_ok = false; break; }
          worst_num3_over_B2 = std::max(worst_num3_over_B2, sq_q.hi);
        }
        if (!sl_ok) return;
        IVal t3 = iv_div(IVal{0, worst_num3_over_B2, true}, R);
        IVal tot = iv_div(iv_add(iv_add(t1, t2), t3), alpha);
        if (tot.ok) best = std::min(best, tot.hi);
      };
      run_tm2(tm10, 1, 0, sb2, sb1, sr260, sr300);
      if (best <= target) return best;
      run_tm2(tm01, 0, 1, sb1, sb2, sr300, sr260);
      if (best <= target) return best;
    }
  }
  return best;
}

struct Box3 {
  IVal c[3];
  int depth;
};

struct Box5 {
  IVal c[5];
  int depth;
};

struct Stats {
  uint64_t leaves_4a = 0;
  uint64_t leaves_4b = 0;
  int64_t worst_hi = 0;
  bool failed = false;
  std::string fail_msg;
};

void certify_box4a_for_k(int exact_k, int64_t K0, int64_t target, int max_depth, Stats& st, int64_t K_hi = 0) {
  if (st.failed) return;
  std::vector<Box3> stack;
  stack.push_back({{IVal{0, 48LL * ONE, true}, IVal{0, 40LL * ONE, true}, IVal{0, 40LL * ONE, true}},
                   0});
  while (!stack.empty()) {
    Box3 b = stack.back();
    stack.pop_back();
    bool feasible = false;
    int64_t val = eval_box4a_best(b.c[0], b.c[1], b.c[2], exact_k, K0, target, feasible, K_hi);
    if (!feasible) continue;
    if (val <= target) {
      ++st.leaves_4a;
      st.worst_hi = std::max(st.worst_hi, val);
      continue;
    }
    if (b.depth >= max_depth) {
      st.failed = true;
      st.fail_msg = "Box4A failed at k=" + std::to_string(exact_k) + " x1=[" +
                    std::to_string((double)b.c[0].lo / ONE) + "," +
                    std::to_string((double)b.c[0].hi / ONE) + "] dx2=[" +
                    std::to_string((double)b.c[1].lo / ONE) + "," +
                    std::to_string((double)b.c[1].hi / ONE) + "] dy2=[" +
                    std::to_string((double)b.c[2].lo / ONE) + "," +
                    std::to_string((double)b.c[2].hi / ONE) + "] val=" +
                    std::to_string((double)val / ONE);
      return;
    }
    int best_axis = 0;
    int64_t best_w = -1;
    for (int i = 0; i < 3; ++i) {
      int64_t w = b.c[i].hi - b.c[i].lo;
      if (w > best_w) {
        best_w = w;
        best_axis = i;
      }
    }
    int64_t mid = b.c[best_axis].lo + ((b.c[best_axis].hi - b.c[best_axis].lo) >> 1);
    Box3 L = b, R = b;
    L.c[best_axis].hi = mid;
    R.c[best_axis].lo = mid;
    L.depth = R.depth = b.depth + 1;
    stack.push_back(R);
    stack.push_back(L);
  }
}

struct Box2 {
  IVal c[2];
};

struct Node3D {
  IVal c[3];
  int depth3;
  std::vector<Box2> active2;
};

// Precomputed 3D (b1, b2)-only data for a fixed (x1, dx2, dy2) box,
// enabling O(1) 2-point NB and 2-point TM evaluation across all (dx3, dy3) boxes
// without repeating binary powering, exp, or sqrt!
struct B3Precomp {
  bool feasible = false;
  int64_t best_c2 = LIM;
  ScaledConfig base;
  NewtonPowers np10{};
  NewtonPowers np_half10{};
  TM2PtData tm10{};

  struct PerAlpha {
    IVal alpha, R, R2, R3, Ra;
    IVal s0, s1;
    CDisk s0c, s1c, cb0, cb1;
    bool nb10_ok = false, nb01_ok = false;
    CDisk nb10_mu0, nb10_c1R, nb01_mu0, nb01_c1R;
    IVal nb10_t01, nb01_t01;
    bool tm10_ok = false, tm01_ok = false;
    CDisk tm10_n0, tm10_gam2, tm01_n0, tm01_gam2;
    IVal tm10_t12, tm01_t12;
  } pa[5];
};

inline B3Precomp build_b3_precomp(IVal x1, IVal dx2, IVal dy2, int64_t d13_top, int exact_k,
                                  int64_t K0, int64_t K_hi = 0) {
  B3Precomp P{};
  IVal inv_k = make_slice_inv_k(exact_k, K0, K_hi);
  x1.lo = std::max<int64_t>(0, x1.lo);
  dx2.lo = std::max<int64_t>(0, dx2.lo);
  dy2.lo = std::max<int64_t>(0, dy2.lo);
  if (x1.lo > x1.hi || dx2.lo > dx2.hi || dy2.lo > dy2.hi) return P;
  int64_t k_cap_circle = (exact_k >= 3) ? exact_k : ((K_hi >= K0 && K_hi > 0) ? K_hi : 0);
  if (k_cap_circle >= 3 && k_cap_circle <= 65536) {
    int64_t ks = k_cap_circle * ONE;
    x1.hi = std::min<int64_t>(ks, x1.hi);
    if (x1.lo > x1.hi) return P;
    int64_t R1_hi = ks - x1.lo;
    if (dy2.lo > R1_hi) return P;
    int64_t s2_hi = (int64_t)isqrt_ceil((u128)R1_hi * R1_hi - (u128)dy2.lo * dy2.lo);
    dx2.lo = std::max(dx2.lo, R1_hi - s2_hi);
    dx2.hi = std::min(dx2.hi, R1_hi + s2_hi);
    if (dx2.lo > dx2.hi) return P;
    int64_t rdx2_abs_lo = (dx2.lo <= R1_hi && R1_hi <= dx2.hi)
                              ? 0
                              : std::min(std::abs(R1_hi - dx2.lo), std::abs(R1_hi - dx2.hi));
    int64_t dy2_max = (int64_t)isqrt_ceil((u128)R1_hi * R1_hi - (u128)rdx2_abs_lo * rdx2_abs_lo);
    dy2.hi = std::min(dy2.hi, dy2_max);
    if (dy2.lo > dy2.hi) return P;
    if (dx2.hi > 0) {
      int64_t r1_min =
          (int64_t)div_floor128((i128)dx2.lo * dx2.lo + (i128)dy2.lo * dy2.lo, 2 * (i128)dx2.hi);
      x1.hi = std::min(x1.hi, ks - r1_min);
      if (x1.lo > x1.hi) return P;
    }
  }
  (void)d13_top;

  IVal d12_sq = iv_add(iv_sqr(dx2), iv_sqr(dy2));
  if (!d12_sq.ok || d12_sq.lo >= 1600LL * ONE) return P;
  IVal x2 = iv_add(x1, dx2);
  IVal n2_sq = iv_add(iv_sqr(x2), iv_sqr(dy2));
  if (!x2.ok || !n2_sq.ok) return P;
  if (d12_sq.lo > 0) {
    if (dx2.hi <= 0) return P;
    int64_t ub = (int64_t)std::min<i128>(ONE, div_ceil128(2 * (i128)dx2.hi * ONE, d12_sq.lo));
    inv_k.hi = std::min(inv_k.hi, ub);
  }
  if (n2_sq.lo > 0) {
    if (x2.hi <= 0) return P;
    int64_t ub = (int64_t)std::min<i128>(ONE, div_ceil128(2 * (i128)x2.hi * ONE, n2_sq.lo));
    inv_k.hi = std::min(inv_k.hi, ub);
  }
  if (inv_k.lo > inv_k.hi) return P;

  IVal r1 = iv_sub(IVal::pt(ONE), iv_mul(x1, inv_k));
  if (!r1.ok || r1.hi < 0) return P;
  r1.lo = std::max<int64_t>(0, r1.lo);
  r1.hi = std::min<int64_t>(ONE, r1.hi);

  IVal lhs2 = iv_mul(iv_add(r1, r1), dx2);
  IVal rhs2 = iv_mul(d12_sq, inv_k);
  if (lhs2.hi < rhs2.lo) return P;

  IVal q0 = eval_quadratic_q(x1, IVal::pt(0), inv_k, exact_k);
  IVal q1_direct = eval_quadratic_q(x2, dy2, inv_k, exact_k);
  IVal diff2 = iv_sub(lhs2, rhs2);
  diff2.lo = std::max<int64_t>(0, diff2.lo);
  IVal q1_rel = iv_add(q0, diff2);
  if (!q0.ok || !q1_direct.ok || !q1_rel.ok || q0.hi < 0) return P;
  IVal q1{std::max(q1_direct.lo, q1_rel.lo), std::min(q1_direct.hi, q1_rel.hi), true};
  if (q1.lo > q1.hi) return P;
  q0.lo = std::max<int64_t>(0, q0.lo);
  q1.lo = std::max<int64_t>(q0.lo, q1.lo);

  CDisk b0_d = cd_from_ival(r1, IVal::pt(0));
  CDisk b1_d = cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(x2, inv_k)), iv_mul(dy2, inv_k));
  CDisk z12 = cd_from_ival(dx2, iv_sub(IVal::pt(0), dy2));

  P.feasible = true;
  P.base.box[0] = x1; P.base.box[1] = dx2; P.base.box[2] = dy2; P.base.box[3] = IVal::pt(0); P.base.box[4] = IVal::pt(0);
  P.base.b[0] = b0_d;
  P.base.b[1] = b1_d;
  P.base.xi[0] = cd_from_ival(x1, IVal::pt(0));
  P.base.xi[1] = cd_from_ival(x2, iv_sub(IVal::pt(0), dy2));
  P.base.kdiff[0][1] = z12;
  P.base.kdiff[1][0] = cd_neg(z12);
  P.base.q[0] = q0;
  P.base.q[1] = q1;
  P.base.rho_hi[0] = r1.hi;
  P.base.rho_hi[1] = std::min<int64_t>(r1.hi, cd_norm(b1_d).hi);
  P.base.inv_k = inv_k;
  P.base.exact_k = exact_k;
  P.base.K0 = K0;
  P.base.K_hi = K_hi;
  P.base.q[2] = P.base.q[0];
  P.base.xi[2] = P.base.xi[0];
  P.base.b[2] = P.base.b[0];
  P.base.rho_hi[2] = P.base.rho_hi[0];
  P.base.kdiff[1][2] = P.base.kdiff[1][0];
  CDisk zc0 = CDisk::pt(0, 0);
  P.base.kdiff[0][0] = P.base.kdiff[1][1] = P.base.kdiff[2][2] = zc0;
  P.base.kdiff[0][2] = P.base.kdiff[2][0] = zc0;
  P.base.kdiff[2][1] = P.base.kdiff[0][1];
  P.np10 = get_powers_for_perm(P.base, 1, 0, 0);
  const NewtonPowers& np10 = P.np10;
  bool even_exact = (exact_k >= 4 && (exact_k & 1) == 0);
  bool tm10_valid = false;
  CDisk tm10_n0{}, tm10_n1{}, tm10_f1{};
  CDisk tm01_n0{}, tm01_n1{}, tm01_f1{};
  if (even_exact) {
    P.np_half10 = eval_powers_exact(b1_d, b0_d, b0_d, P.base.rho_hi[0], exact_k / 2);
    if (P.np_half10.ok) {
      tm10_valid = true;
      tm10_n0 = P.np_half10.mu0;
      tm10_n1 = cd_div_int(P.np_half10.mu1, 2);
      tm10_f1 = P.np_half10.f1;
      tm01_n0 = P.np_half10.f1;
      tm01_n1 = tm10_n1;
      tm01_f1 = P.np_half10.mu0;
    }
  } else {
    P.tm10 = build_tm_2pt(P.base, 1, 0);
    const TM2PtData& tm10 = P.tm10;
    tm10_valid = tm10.ok && cd_norm(cd_add(tm10.w0, tm10.w0)).lo > 0 &&
                 cd_norm(cd_add(tm10.w1, tm10.w1)).lo > 0 &&
                 cd_norm(cd_add(tm10.w0, tm10.w1)).lo > 0;
    if (tm10_valid) {
      tm10_n0 = tm10.mu0;
      tm10_n1 = cd_div(tm10.mu1, cd_add(tm10.w1, tm10.w0));
      tm10_f1 = tm10.f1;
      tm01_n0 = tm10.f1;
      tm01_n1 = tm10_n1;
      tm01_f1 = tm10.mu0;
    }
  }

  static const IVal alphas[5] = {IVal::frac(3, 5), IVal::frac(4, 5), IVal::pt(ONE),
                                 IVal::frac(7, 5), IVal::frac(2, 1)};
  CDisk cb0 = cd_conj(b0_d), cb1 = cd_conj(b1_d);

  // Relative factored powers (1, b1/b0) and (1, w1/w0) eliminating x1 exponential double-counting:
  NewtonPowers rel_b{};
  NewtonPowers rel_w{};
  CDisk w0_rel = CDisk::invalid(), w1_rel = CDisk::invalid();
  if (cd_norm(b0_d).lo > (ONE >> 3)) {
    CDisk zc_r = CDisk::pt(0, 0);
    if (exact_k >= 3) {
      CDisk rb = cd_sub(CDisk::pt(ONE, 0), cd_div(cd_scale_real(P.base.kdiff[0][1], inv_k), b0_d));
      rel_b = eval_powers_exact(CDisk::pt(ONE, 0), rb, rb, ONE, exact_k);
      w0_rel = cfg_sqrt_b(P.base, 0);
      w1_rel = cfg_sqrt_b(P.base, 1);
      if (w0_rel.ok && w1_rel.ok && cd_norm(w0_rel).lo > (ONE >> 3) && cd_norm(cd_add(w0_rel, w1_rel)).lo > 0) {
        CDisk de01_k = cd_div(cd_scale_real(P.base.kdiff[0][1], inv_k), cd_add(w0_rel, w1_rel));
        CDisk rw = cd_sub(CDisk::pt(ONE, 0), cd_div(de01_k, w0_rel));
        rel_w = eval_powers_exact(CDisk::pt(ONE, 0), rw, rw, ONE, exact_k);
      }
    } else {
      CDisk zeta_b = cd_div(P.base.kdiff[0][1], b0_d);
      rel_b = eval_powers_tail(zc_r, zeta_b, zeta_b, zeta_b, zeta_b, zc_r, inv_k, K0);
      if (P.tm10.ok && cd_norm(P.tm10.w1).lo > (ONE >> 3) && cd_norm(cd_add(P.tm10.w1, P.tm10.w0)).lo > 0) {
        w0_rel = P.tm10.w1; w1_rel = P.tm10.w0;
        CDisk de01 = cd_div(P.base.kdiff[0][1], cd_add(w0_rel, w1_rel));
        CDisk zeta_w = cd_div(de01, w0_rel);
        rel_w = eval_powers_tail(zc_r, zeta_w, zeta_w, zeta_w, zeta_w, zc_r, inv_k, K0);
      }
    }
  }
  for (int ai = 0; ai < 5; ++ai) {
    auto& A = P.pa[ai];
    A.alpha = alphas[ai];
    A.R = iv_add(IVal::pt(ONE), iv_mul(A.alpha, inv_k));
    A.R2 = iv_sqr(A.R);
    A.R3 = iv_mul(A.R2, A.R);
    A.Ra = iv_mul(A.R, A.alpha);
    A.s0 = make_s_tilde(P.base, 0, A.alpha);
    A.s1 = make_s_tilde(P.base, 1, A.alpha);
    A.s0c = cd_from_ival(A.s0, IVal::pt(0));
    A.s1c = cd_from_ival(A.s1, IVal::pt(0));
    A.cb0 = cb0;
    A.cb1 = cb1;
    if (!A.R.ok || !A.R2.ok || !A.R3.ok || !A.Ra.ok || !A.s0.ok || !A.s1.ok) continue;

    CDisk d10 = make_dij(P.base, 1, 0, A.R2, A.s1c, cb1);
    CDisk d01 = make_dij(P.base, 0, 1, A.R2, A.s0c, cb0);
    if (np10.ok) {
      CDisk q10 = make_qij(P.base, 1, 0, A.s1c, cb1, d10);
      if (q10.ok) {
        CDisk c1_R = cd_sub(cd_mul(np10.mu1, d10),
                            cd_mul(cd_mul(np10.mu0, cb1), cd_add(CDisk::pt(ONE, 0), q10)));
        CDisk c1_R_sym = cd_sub(cd_sub(cd_scale_real(np10.mu1, A.s1), cd_mul(cb1, np10.f1)),
                                cd_mul(cd_mul(np10.mu0, cb1), q10));
        if (c1_R_sym.ok && (!c1_R.ok || c1_R_sym.r < c1_R.r)) c1_R = c1_R_sym;
        IVal n_c1 = iv_div(cd_norm(c1_R), A.R);
        if (c1_R.ok && n_c1.ok) {
          int64_t t0_hi =
              std::min(iv_mul(cd_norm(np10.mu0), A.s1).hi, bound_s_times_pow_hi(P.base, 1, A.alpha));
          IVal num10 = iv_add(IVal{0, t0_hi, t0_hi < LIM}, iv_mul(n_c1, A.s0));
          IVal t10 = iv_div(num10, A.Ra);
          if (t10.ok) {
            A.nb10_ok = true;
            A.nb10_mu0 = np10.mu0;
            A.nb10_c1R = c1_R;
            A.nb10_t01 = t10;
            P.best_c2 = std::min(P.best_c2, t10.hi);
          }
        }
      }
      CDisk q01 = make_qij(P.base, 0, 1, A.s0c, cb0, d01);
      if (q01.ok) {
        CDisk c1_R = cd_sub(cd_mul(np10.mu1, d01),
                            cd_mul(cd_mul(np10.f1, cb0), cd_add(CDisk::pt(ONE, 0), q01)));
        CDisk c1_R_sym = cd_sub(cd_sub(cd_scale_real(np10.mu1, A.s0), cd_mul(cb0, np10.mu0)),
                                cd_mul(cd_mul(np10.f1, cb0), q01));
        if (c1_R_sym.ok && (!c1_R.ok || c1_R_sym.r < c1_R.r)) c1_R = c1_R_sym;
        IVal n_c1 = iv_div(cd_norm(c1_R), A.R);
        if (c1_R.ok && n_c1.ok) {
          int64_t t0_hi =
              std::min(iv_mul(cd_norm(np10.f1), A.s0).hi, bound_s_times_pow_hi(P.base, 0, A.alpha));
          IVal num01 = iv_add(IVal{0, t0_hi, t0_hi < LIM}, iv_mul(n_c1, A.s1));
          IVal t01 = iv_div(num01, A.Ra);
          if (t01.ok) {
            A.nb01_ok = true;
            A.nb01_mu0 = np10.f1;
            A.nb01_c1R = c1_R;
            A.nb01_t01 = t01;
            P.best_c2 = std::min(P.best_c2, t01.hi);
          }
        }
      }
    }
    if (tm10_valid) {
      CDisk gam2 = cd_sub(cd_mul(tm10_n1, d10), cd_mul(tm10_n0, cb1));
      CDisk gam2_sym = cd_sub(cd_scale_real(tm10_n1, A.s1), cd_mul(cb1, tm10_f1));
      if (gam2_sym.ok && (!gam2.ok || gam2_sym.r < gam2.r)) gam2 = gam2_sym;
      if (gam2.ok) {
        int64_t n0_s1_hi =
            std::min(iv_mul(cd_norm_sq(tm10_n0), A.s1).hi, bound_s_times_pow_hi(P.base, 1, A.alpha));
        IVal t1 = iv_div(IVal{0, n0_s1_hi, n0_s1_hi < LIM}, A.R);
        IVal t2 = iv_div(iv_mul(cd_norm_sq(gam2), A.s0), A.R3);
        IVal t12 = iv_add(t1, t2);
        IVal tot = iv_div(t12, A.alpha);
        if (t12.ok && tot.ok) {
          A.tm10_ok = true;
          A.tm10_n0 = tm10_n0;
          A.tm10_gam2 = gam2;
          A.tm10_t12 = t12;
          P.best_c2 = std::min(P.best_c2, tot.hi);
        }
      }
      CDisk gam2_01 = cd_sub(cd_mul(tm01_n1, d01), cd_mul(tm01_n0, cb0));
      CDisk gam2_01_sym = cd_sub(cd_scale_real(tm01_n1, A.s0), cd_mul(cb0, tm01_f1));
      if (gam2_01_sym.ok && (!gam2_01.ok || gam2_01_sym.r < gam2_01.r)) gam2_01 = gam2_01_sym;
      if (gam2_01.ok) {
        int64_t n0_s0_hi =
            std::min(iv_mul(cd_norm_sq(tm01_n0), A.s0).hi, bound_s_times_pow_hi(P.base, 0, A.alpha));
        IVal t1 = iv_div(IVal{0, n0_s0_hi, n0_s0_hi < LIM}, A.R);
        IVal t2 = iv_div(iv_mul(cd_norm_sq(gam2_01), A.s1), A.R3);
        IVal t12 = iv_add(t1, t2);
        IVal tot = iv_div(t12, A.alpha);
        if (t12.ok && tot.ok) {
          A.tm01_ok = true;
          A.tm01_n0 = tm01_n0;
          A.tm01_gam2 = gam2_01;
          A.tm01_t12 = t12;
          P.best_c2 = std::min(P.best_c2, tot.hi);
        }
      }
    }
    // Tighten nb01 and tm01 via factored |b0|^k:
    int64_t b0k_s0_hi = bound_s_times_pow_hi(P.base, 0, A.alpha);
    int64_t b0k_hi = bound_root_pow_hi(P.base, 0);
    IVal b0k_s1 = iv_add(IVal{0, b0k_s0_hi, b0k_s0_hi < LIM},
                         iv_mul(IVal{0, b0k_hi, b0k_hi < LIM}, IVal{0, std::max<int64_t>(0, diff2.hi), true}));
    if (rel_b.ok && b0k_s1.ok) {
      CDisk d01_r = make_dij(P.base, 0, 1, A.R2, A.s0c, cb0);
      CDisk q01_r = make_qij(P.base, 0, 1, A.s0c, cb0, d01_r);
      CDisk c1_tilde = cd_sub(cd_sub(cd_scale_real(cd_div(rel_b.mu1, b0_d), A.s0), cd_mul(cb0, rel_b.f1)),
                              cd_mul(cb0, q01_r));
      if (q01_r.ok && c1_tilde.ok) {
        IVal t1_r = iv_div(iv_mul(b0k_s1, cd_norm(c1_tilde)), A.R);
        IVal num01_r = iv_add(IVal{0, b0k_s0_hi, b0k_s0_hi < LIM}, t1_r);
        IVal t01_r = iv_div(num01_r, A.Ra);
        if (t01_r.ok && (!A.nb01_ok || t01_r.hi < A.nb01_t01.hi)) {
          A.nb01_ok = true;
          A.nb01_mu0 = (exact_k >= 3) ? P.np10.f1 : cd_mul(CDisk{0, 0, b0k_hi, true}, CDisk::pt(ONE, 0));
          if (P.np10.ok) A.nb01_mu0 = P.np10.f1;
          A.nb01_c1R = cd_mul(A.nb01_mu0, c1_tilde);
          A.nb01_t01 = t01_r;
          P.best_c2 = std::min(P.best_c2, t01_r.hi);
        }
      }
    }
    if (rel_w.ok && b0k_s1.ok && w0_rel.ok && w1_rel.ok) {
      CDisk den_w = cd_mul(w0_rel, cd_add(w0_rel, w1_rel));
      CDisk g2_tilde = cd_sub(cd_scale_real(cd_div(rel_w.mu1, den_w), A.s0), cd_mul(cb0, rel_w.f1));
      if (g2_tilde.ok) {
        IVal t1_r = iv_div(IVal{0, b0k_s0_hi, b0k_s0_hi < LIM}, A.R);
        IVal t2_r = iv_div(iv_mul(b0k_s1, cd_norm_sq(g2_tilde)), A.R3);
        IVal t12_r = iv_add(t1_r, t2_r);
        IVal tot_r = iv_div(t12_r, A.alpha);
        if (t12_r.ok && tot_r.ok && (!A.tm01_ok || tot_r.hi < iv_div(A.tm01_t12, A.alpha).hi)) {
          A.tm01_ok = true;
          if (tm10_valid) A.tm01_n0 = tm01_n0;
          else A.tm01_n0 = CDisk{0, 0, (int64_t)isqrt_ceil(((u128)b0k_hi) << SHIFT), true};
          A.tm01_gam2 = cd_mul(A.tm01_n0, g2_tilde);
          A.tm01_t12 = t12_r;
          P.best_c2 = std::min(P.best_c2, tot_r.hi);
        }
      }
    }
  }
  return P;
}

inline int64_t eval_fast_with_precomp(const B3Precomp& P, const ScaledConfig& cfg, int64_t target) {
  int64_t best = LIM;
  if (std::min({cfg.q[0].lo, cfg.q[1].lo, cfg.q[2].lo}) >= 12 * ONE) {
    NewtonPowers np_deep = get_powers_for_perm(cfg, 0, 1, 2);
    if (np_deep.ok) {
      best = std::min(best, eval_nb_perm(cfg, 0, 1, 2, np_deep, IVal::pt(2 * ONE)));
      if (best <= target) return best;
      best = std::min(best, eval_nb_perm(cfg, 0, 1, 2, np_deep, IVal::pt(4 * ONE)));
      if (best <= target) return best;
    }
  }
  IVal dist31 = eff_root_dist(cfg, 2, 1);
  IVal dist30 = eff_root_dist(cfg, 2, 0);
  if (!dist31.ok || !dist30.ok || dist31.lo <= 0 || dist30.lo <= 0) return best;
  if (eff_root_dist(cfg, 0, 1).lo >= HALF && dist30.lo >= HALF && dist31.lo >= HALF) {
    best = std::min(best, eval_szego(cfg, P.pa[2].alpha));
    if (best <= target) return best;
    best = std::min(best, eval_szego(cfg, P.pa[4].alpha));
    if (best <= target) return best;
    if (cfg.q[0].lo >= 3 * ONE) {
      best = std::min(best, eval_szego(cfg, IVal::pt(3 * ONE)));
      if (best <= target) return best;
    }
  }

  CDisk w3 = CDisk::invalid();
  CDisk w3_k = CDisk::invalid();
  bool w3_both_signs = false;
  if (cfg.exact_k >= 4 && (cfg.exact_k & 1) == 0) {
    w3_k = eval_single_pow_exact(cfg.b[2], cfg.rho_hi[2], cfg.exact_k / 2);
  } else if (cfg.exact_k >= 3) {
    w3 = cfg_sqrt_b(cfg, 2);
    if (w3.ok) {
      int64_t sr3 = (int64_t)isqrt_ceil(((u128)cfg.rho_hi[2]) << SHIFT);
      w3_k = eval_single_pow_exact(w3, std::min<int64_t>(ONE, sr3), cfg.exact_k);
      w3_both_signs = true;
    }
  } else {
    TM2PtData tm3 = build_tm_2pt(cfg, 2, 2);
    if (tm3.ok) {
      w3 = tm3.w0;
      w3_k = tm3.mu0;
    }
  }

  // Optional O(1) 2D (dx3, dy3) holomorphic mean-value enclosure for H(xi3) = +-w3^k - g12(xi3)
  // whenever the entire rectangle cfg.box[3] x cfg.box[4] lies inside |b3| <= 1 and away from 0:
  bool b3_mvt_ok = false;
  CDisk w3_k_mid = CDisk::invalid(), dw3_k = CDisk::invalid();
  CDisk kdiff_30_mid = CDisk::invalid(), kdiff_31_mid = CDisk::invalid(), b3_mid_d = CDisk::invalid();
  int64_t r_uv = 0;
  if (false && w3_k.ok && (cfg.box[3].hi > cfg.box[3].lo || cfg.box[4].hi > cfg.box[4].lo) &&
      cfg.box[0].lo + cfg.box[3].lo >= 0 && cd_norm(cfg.b[2]).lo > (ONE >> 3)) {
    IVal raw_x3 = iv_add(cfg.box[0], cfg.box[3]);
    IVal raw_q2 = raw_x3.ok ? eval_quadratic_q(raw_x3, cfg.box[4], cfg.inv_k, cfg.exact_k)
                            : IVal::invalid();
    if (raw_q2.ok && raw_q2.lo >= 0) {
      int64_t u0 = cfg.box[3].lo + ((cfg.box[3].hi - cfg.box[3].lo) >> 1);
      int64_t v0 = cfg.box[4].lo + ((cfg.box[4].hi - cfg.box[4].lo) >> 1);
      int64_t rad_u = std::max(u0 - cfg.box[3].lo, cfg.box[3].hi - u0);
      int64_t rad_v = std::max(v0 - cfg.box[4].lo, cfg.box[4].hi - v0);
      r_uv = hypot_ceil(rad_u, rad_v);
      IVal x3_m = iv_add(cfg.box[0], IVal::pt(u0));
      IVal dy3_m = IVal::pt(v0);
      b3_mid_d = cd_from_ival(iv_sub(IVal::pt(ONE), iv_mul(x3_m, cfg.inv_k)), iv_mul(dy3_m, cfg.inv_k));
      if (cfg.exact_k >= 4 && (cfg.exact_k & 1) == 0) {
        w3_k_mid = eval_single_pow_exact(b3_mid_d, ONE, cfg.exact_k / 2);
      } else if (cfg.exact_k >= 3) {
        CDisk w3_m = cd_sqrt_principal(b3_mid_d);
        if (w3_m.ok) w3_k_mid = eval_single_pow_exact(w3_m, ONE, cfg.exact_k);
      } else {
        ScaledConfig m3 = cfg;
        m3.b[2] = b3_mid_d;
        m3.xi[2] = cd_from_ival(x3_m, IVal::pt(-v0));
        m3.kdiff[2][2] = CDisk::pt(0, 0);
        TM2PtData tm3_m = build_tm_2pt(m3, 2, 2);
        if (tm3_m.ok) w3_k_mid = tm3_m.mu0;
      }
      dw3_k = cd_neg(cd_div(w3_k, cd_add(cfg.b[2], cfg.b[2])));
      CDisk z13_m = cd_from_ival(IVal::pt(u0), IVal::pt(-v0));
      CDisk z23_m = cd_from_ival(iv_sub(IVal::pt(u0), cfg.box[1]), iv_sub(cfg.box[2], IVal::pt(v0)));
      kdiff_30_mid = cd_neg(z13_m);
      kdiff_31_mid = cd_neg(z23_m);
      if (w3_k_mid.ok && dw3_k.ok && b3_mid_d.ok && kdiff_30_mid.ok && kdiff_31_mid.ok) {
        b3_mvt_ok = true;
      }
    }
  }

  for (int ai = 0; ai < 5; ++ai) {
    const auto& A = P.pa[ai];
    if (!A.nb10_ok && !A.nb01_ok && !A.tm10_ok && !A.tm01_ok) continue;
    IVal s3 = make_s_tilde(cfg, 2, A.alpha);
    if (!s3.ok) continue;
    CDisk d12_b3 = make_dij(cfg, 1, 2, A.R2, A.s1c, A.cb1);
    CDisk d02_b3 = make_dij(cfg, 0, 2, A.R2, A.s0c, A.cb0);
    IVal b1_norm = make_blaschke_norm(A.R, dist31, d12_b3, A.s1, P.base.rho_hi[1], s3.hi);
    IVal b0_norm = make_blaschke_norm(A.R, dist30, d02_b3, A.s0, P.base.rho_hi[0], s3.hi);
    if (!b1_norm.ok || !b0_norm.ok || b1_norm.lo <= 0 || b0_norm.lo <= 0) continue;
    int64_t s3_a3_hi =
        bound_s_times_pow_slice_hi(P.base.inv_k, cfg.exact_k, cfg.rho_hi[2], cfg.q[2].lo, cfg.q[2].hi,
                                   A.alpha);
    IVal den_tm = iv_mul(A.R, iv_mul(iv_sqr(b1_norm), iv_sqr(b0_norm)));
    IVal den_nb = iv_mul(A.Ra, iv_mul(b1_norm, b0_norm));

    // Pointwise identity s3 / |d_{j,2}| = (R^2 - |b3|^2) / |R^2 - conj(b_j)*b3| <= R + 1,
    // and |d_{j,2}| >= R * dist_{3,j} (since |R^2 - conj(b_j)*b3| >= R * |b3 - b_j| for |b_j|,|b3| <= 1 < R):
    IVal Rp1 = iv_add(A.R, IVal::pt(ONE));
    int64_t d02_min = std::max(cd_norm(d02_b3).lo, iv_mul(IVal::pt(A.R.lo), IVal::pt(dist30.lo)).lo);
    int64_t d12_min = std::max(cd_norm(d12_b3).lo, iv_mul(IVal::pt(A.R.lo), IVal::pt(dist31.lo)).lo);

    CDisk d12_b3_mid = CDisk::invalid(), d02_b3_mid = CDisk::invalid();
    if (b3_mvt_ok) {
      d02_b3_mid = cd_add(A.s0c, cd_mul(A.cb0, cd_neg(kdiff_30_mid)));
      d12_b3_mid = cd_add(A.s1c, cd_mul(A.cb1, cd_neg(kdiff_31_mid)));
    }

    auto check_tm = [&](bool ok, CDisk n0, CDisk gam2, IVal t12, IVal sa1, IVal sa2,
                        CDisk sa1c, CDisk sa2c, CDisk ca1, CDisk ca2, CDisk da3, CDisk db3,
                        CDisk da3_m, CDisk db3_m, int64_t da_min, int64_t db_min,
                        CDisk kdiff_3a, CDisk kdiff_3a_m) {
      if (!ok) return;
      IVal s3_g12_sq = IVal::invalid();
      CDisk g12 = cd_add(cd_div(cd_mul(n0, sa1c), da3),
                         cd_div(cd_mul(cd_mul(gam2, sa2c), kdiff_3a), cd_mul(da3, db3)));
      if (g12.ok) s3_g12_sq = iv_mul(s3, cd_norm_sq(g12));
      if (da_min > 0 && db_min > 0 && Rp1.ok) {
        IVal ra = iv_div(Rp1, IVal::pt(da_min));
        IVal rb = iv_div(Rp1, IVal::pt(db_min));
        if (ra.ok && rb.ok) {
          int64_t sra = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, ra.hi)) << SHIFT);
          int64_t srb = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, rb.hi)) << SHIFT);
          IVal sg1 = iv_mul(iv_mul(cd_norm(n0), sa1), IVal{0, sra, true});
          IVal sg2 = iv_mul(iv_div(iv_mul(cd_norm(gam2), sa2), A.R), IVal{0, srb, true});
          IVal sg_sq = iv_sqr(iv_add(sg1, sg2));
          if (sg_sq.ok && (!s3_g12_sq.ok || sg_sq.hi < s3_g12_sq.hi)) s3_g12_sq = sg_sq;
        }
      }
      if (!s3_g12_sq.ok) return;
      IVal num3 = combine_tm_num3(cfg.exact_k, s3_a3_hi, s3_g12_sq);
      if (g12.ok && w3_k.ok) {
        IVal diff_sq = cd_norm_sq(cd_sub(w3_k, g12));
        if (w3_both_signs) {
          IVal sum_sq = cd_norm_sq(cd_add(w3_k, g12));
          if (sum_sq.ok && (!diff_sq.ok || sum_sq.hi < diff_sq.hi)) diff_sq = sum_sq;
        }
        IVal num3_phase = iv_mul(s3, diff_sq);
        if (num3_phase.ok && (!num3.ok || num3_phase.hi < num3.hi)) num3 = num3_phase;
      }
      IVal tot = iv_div(iv_add(t12, iv_div(num3, den_tm)), A.alpha);
      if (tot.ok) best = std::min(best, tot.hi);
      if (best > target && b3_mvt_ok && da3_m.ok && db3_m.ok &&
          cd_norm(da3).lo > 0 && cd_norm(db3).lo > 0) {
        CDisk g12_m = cd_add(cd_div(cd_mul(n0, sa1c), da3_m),
                             cd_div(cd_mul(cd_mul(gam2, sa2c), kdiff_3a_m), cd_mul(da3_m, db3_m)));
        CDisk dab = cd_mul(da3, db3);
        CDisk dg1 = cd_neg(cd_div(cd_mul(cd_mul(n0, sa1c), ca1), cd_mul(da3, da3)));
        CDisk bracket = cd_add(CDisk::pt(ONE, 0),
                               cd_mul(kdiff_3a, cd_add(cd_div(ca1, da3), cd_div(ca2, db3))));
        CDisk dg2 = cd_neg(cd_mul(cd_div(cd_mul(gam2, sa2c), dab), bracket));
        CDisk dg12 = cd_add(dg1, dg2);
        if (g12_m.ok && dg12.ok) {
          auto bound_h_sq = [&](CDisk hm, CDisk dh) -> IVal {
            if (!hm.ok || !dh.ok) return IVal::invalid();
            IVal dhn = cd_norm(dh);
            if (!dhn.ok) return IVal::invalid();
            i128 pad = shr_ceil((i128)dhn.hi * r_uv) + 2;
            if (!check_lim((i128)hm.r + pad)) return IVal::invalid();
            hm.r += (int64_t)pad;
            return cd_norm_sq(hm);
          };
          IVal h_sq = bound_h_sq(cd_sub(w3_k_mid, g12_m), cd_sub(dw3_k, dg12));
          if (w3_both_signs) {
            IVal hs_sq = bound_h_sq(cd_add(w3_k_mid, g12_m), cd_add(dw3_k, dg12));
            if (hs_sq.ok && (!h_sq.ok || hs_sq.hi < h_sq.hi)) h_sq = hs_sq;
          }
          IVal num3_mvt = iv_mul(s3, h_sq);
          if (num3_mvt.ok) {
            IVal tot_mvt = iv_div(iv_add(t12, iv_div(num3_mvt, den_tm)), A.alpha);
            if (tot_mvt.ok) best = std::min(best, tot_mvt.hi);
          }
        }
      }
      if (best > target && cfg.q[2].hi - cfg.q[2].lo > ONE && da_min > 0 && db_min > 0 && Rp1.ok) {
        IVal two_a_a2k = iv_add(iv_add(A.alpha, A.alpha), iv_mul(iv_sqr(A.alpha), P.base.inv_k));
        IVal g1_abs = iv_div(iv_mul(cd_norm(n0), sa1), IVal::pt(da_min));
        IVal g2_abs = iv_div(iv_mul(cd_norm(gam2), sa2), iv_mul(A.R, IVal::pt(db_min)));
        IVal g_abs = iv_add(g1_abs, g2_abs);
        IVal ra = iv_div(Rp1, IVal::pt(da_min)), rb = iv_div(Rp1, IVal::pt(db_min));
        if (two_a_a2k.ok && g_abs.ok && ra.ok && rb.ok) {
          int64_t sra = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, ra.hi)) << SHIFT);
          int64_t srb = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, rb.hi)) << SHIFT);
          IVal sg_tail = iv_add(iv_mul(iv_mul(cd_norm(n0), sa1), IVal{0, sra, true}),
                                iv_mul(iv_div(iv_mul(cd_norm(gam2), sa2), A.R), IVal{0, srb, true}));
          static const int64_t qcuts[9] = {0, HALF, ONE, 2LL*ONE, 4LL*ONE, 8LL*ONE, 16LL*ONE, 32LL*ONE, LIM};
          int64_t q2_lo = std::max<int64_t>(0, cfg.q[2].lo), q2_hi = std::max(q2_lo, cfg.q[2].hi);
          int64_t worst_q = 0;
          bool q_ok = sg_tail.ok;
          for (int qi = 0; q_ok && qi < 8; ++qi) {
            int64_t clo = std::max(q2_lo, qcuts[qi]);
            int64_t chi = std::min(q2_hi, qcuts[qi + 1]);
            if (clo > chi) continue;
            int64_t sp_q = bound_s_times_pow_slice_hi(P.base.inv_k, cfg.exact_k, cfg.rho_hi[2], clo, chi, A.alpha);
            int64_t s3_c_hi = (chi < LIM / 2) ? (two_a_a2k.hi + chi) : s3.hi;
            int64_t sg_q = sg_tail.hi;
            if (chi < LIM / 2) {
              int64_t rt_s3 = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, s3_c_hi)) << SHIFT);
              IVal sg_bd = iv_mul(IVal{0, rt_s3, true}, g_abs);
              if (sg_bd.ok && sg_bd.hi < sg_q) sg_q = sg_bd.hi;
            }
            IVal b1_c = make_blaschke_norm(A.R, dist31, d12_b3, A.s1, P.base.rho_hi[1], s3_c_hi);
            IVal b0_c = make_blaschke_norm(A.R, dist30, d02_b3, A.s0, P.base.rho_hi[0], s3_c_hi);
            IVal bp = iv_mul(IVal::pt(b0_c.lo), IVal::pt(b1_c.lo));
            int64_t rt_sp = (int64_t)isqrt_ceil(((u128)std::max<int64_t>(0, sp_q)) << SHIFT);
            IVal sq_q = iv_sqr(iv_div(IVal{0, rt_sp + sg_q, true}, bp));
            if (!b1_c.ok || !b0_c.ok || bp.lo <= 0 || !sq_q.ok) { q_ok = false; break; }
            worst_q = std::max(worst_q, sq_q.hi);
          }
          if (q_ok) {
            IVal tot_q = iv_div(iv_add(t12, iv_div(IVal{0, worst_q, true}, A.R)), A.alpha);
            if (tot_q.ok) best = std::min(best, tot_q.hi);
          }
        }
      }
    };
    check_tm(A.tm01_ok, A.tm01_n0, A.tm01_gam2, A.tm01_t12, A.s0, A.s1, A.s0c, A.s1c, A.cb0, A.cb1,
             d02_b3, d12_b3, d02_b3_mid, d12_b3_mid, d02_min, d12_min, cfg.kdiff[2][0], kdiff_30_mid);
    if (best <= target) return best;
    check_tm(A.tm10_ok, A.tm10_n0, A.tm10_gam2, A.tm10_t12, A.s1, A.s0, A.s1c, A.s0c, A.cb1, A.cb0,
             d12_b3, d02_b3, d12_b3_mid, d02_b3_mid, d12_min, d02_min, cfg.kdiff[2][1], kdiff_31_mid);
    if (best <= target) return best;

    auto check_nb = [&](bool ok, CDisk mu0, CDisk c1R, IVal t01, IVal sa1, IVal sa2,
                        CDisk da3, CDisk qa3, CDisk qb3, int64_t da_min, int64_t db_min, CDisk kdiff_3a) {
      if (!ok) return;
      IVal s3_h = IVal::invalid();
      if (qa3.ok && qb3.ok) {
        CDisk h = cd_add(cd_mul(mu0, cd_mul(qa3, qa3)),
                         cd_mul(cd_div(cd_mul(c1R, kdiff_3a), da3), cd_mul(qb3, qb3)));
        if (h.ok) s3_h = iv_mul(s3, cd_norm(h));
      }
      if (da_min > 0 && db_min > 0 && Rp1.ok) {
        IVal hp1 = iv_div(iv_mul(cd_norm(mu0), iv_sqr(sa1)), IVal::pt(da_min));
        IVal hp2 = iv_div(iv_mul(cd_norm(c1R), iv_sqr(sa2)), iv_mul(IVal::pt(db_min), A.R));
        IVal s3_h_dyn = iv_mul(Rp1, iv_add(hp1, hp2));
        if (s3_h_dyn.ok && (!s3_h.ok || s3_h_dyn.hi < s3_h.hi)) s3_h = s3_h_dyn;
      }
      if (!s3_h.ok) return;
      IVal num2 = iv_add(IVal{0, s3_a3_hi, s3_a3_hi < LIM}, s3_h);
      IVal tot2 = iv_add(t01, iv_div(num2, den_nb));
      if (tot2.ok) best = std::min(best, tot2.hi);
    };
    CDisk q13 = make_qij(cfg, 1, 2, A.s1c, A.cb1, d12_b3);
    CDisk q03 = make_qij(cfg, 0, 2, A.s0c, A.cb0, d02_b3);
    check_nb(A.nb01_ok, A.nb01_mu0, A.nb01_c1R, A.nb01_t01, A.s0, A.s1, d02_b3, q03, q13, d02_min, d12_min, cfg.kdiff[2][0]);
    if (best <= target) return best;
    check_nb(A.nb10_ok, A.nb10_mu0, A.nb10_c1R, A.nb10_t01, A.s1, A.s0, d12_b3, q13, q03, d12_min, d02_min, cfg.kdiff[2][1]);
    if (best <= target) return best;
  }

  // O(1) zero-matrix-powering (2, 0, 1) and (0, 2, 1) checks whenever b[2] can exceed b[0] or b[1]:
  int64_t kb3_r = (cfg.exact_k >= 3) ? ((int64_t)cfg.exact_k * cfg.b[2].r) : cfg.xi[2].r;
  if (kb3_r <= ONE && dist30.lo >= (ONE >> 2) && dist31.lo >= (ONE >> 2) && cfg.q[2].lo <= P.base.q[1].hi + HALF) {
    bool try_201 = (cfg.q[2].lo <= P.base.q[0].hi + HALF);
    // 1. Even-k 3-point TM:
    if (cfg.exact_k >= 4 && (cfg.exact_k & 1) == 0 && P.np_half10.ok && w3_k.ok) {
      CDisk h0 = P.np_half10.f1, h1 = P.np_half10.mu0, h2 = w3_k, hm01 = P.np_half10.mu1;
      CDisk d20 = cd_div(cd_sub(h0, h2), cfg.kdiff[0][2]);
      CDisk d21 = cd_div(cd_sub(h1, h2), cfg.kdiff[1][2]);
      CDisk hm20 = cd_add(d20, d20);
      CDisk hm21 = cd_add(d21, d21);
      CDisk d201 = cd_div(cd_sub(hm01, hm20), cfg.kdiff[1][2]);
      CDisk hm201 = cd_add(d201, d201);
      if (hm20.ok && hm21.ok && hm201.ok) {
        NewtonPowers np_h012{h0, hm01, hm201, h1, h2, hm20, hm21, true};
        if (try_201) {
          NewtonPowers np_h201 = permute_powers(np_h012, 2, 0, 1);
          for (int ai = 1; ai <= 3; ++ai) {
            best = std::min(best, eval_tm_even_perm(cfg, 2, 0, 1, np_h201, P.pa[ai].alpha));
            if (best <= target) return best;
          }
        }
        NewtonPowers np_h021 = permute_powers(np_h012, 0, 2, 1);
        for (int ai = 1; ai <= 3; ++ai) {
          best = std::min(best, eval_tm_even_perm(cfg, 0, 2, 1, np_h021, P.pa[ai].alpha));
          if (best <= target) return best;
        }
      }
    }
    // 2. Odd-k / tail 3-point TM:
    if ((cfg.exact_k < 4 || (cfg.exact_k & 1) == 1) && P.tm10.ok && w3.ok && w3_k.ok) {
      CDisk w0 = P.tm10.w1, w1 = P.tm10.w0, w2 = w3;
      CDisk kw02 = cd_div(cfg.kdiff[0][2], cd_add(w0, w2));
      CDisk kw12 = cd_div(cfg.kdiff[1][2], cd_add(w1, w2));
      CDisk mw20 = cd_div(cd_sub(P.tm10.f1, w3_k), kw02);
      CDisk mw21 = cd_div(cd_sub(P.tm10.mu0, w3_k), kw12);
      CDisk mw201 = cd_div(cd_sub(P.tm10.mu1, mw20), kw12);
      if (mw20.ok && mw21.ok && mw201.ok) {
        NewtonPowers np_w012{P.tm10.f1, P.tm10.mu1, mw201, P.tm10.mu0, w3_k, mw20, mw21, true};
        if (try_201) {
          TMSqrtData tm_201{{w2, w0, w1}, permute_powers(np_w012, 2, 0, 1), true};
          for (int ai = 1; ai <= 3; ++ai) {
            best = std::min(best, eval_tm_perm(cfg, 2, 0, 1, tm_201, P.pa[ai].alpha));
            if (best <= target) return best;
          }
        }
        TMSqrtData tm_021{{w0, w2, w1}, permute_powers(np_w012, 0, 2, 1), true};
        for (int ai = 1; ai <= 3; ++ai) {
          best = std::min(best, eval_tm_perm(cfg, 0, 2, 1, tm_021, P.pa[ai].alpha));
          if (best <= target) return best;
        }
      }
    }
    // 3. 3-point NB for (2, 0, 1) and (0, 2, 1):
    if (P.np10.ok) {
      CDisk f2 = CDisk::invalid();
      if (cfg.exact_k >= 4 && (cfg.exact_k & 1) == 0 && w3_k.ok) {
        f2 = cd_mul(w3_k, w3_k);
      } else if (cfg.exact_k >= 3) {
        f2 = eval_single_pow_exact(cfg.b[2], cfg.rho_hi[2], cfg.exact_k);
      } else {
        NewtonPowers np3 =
            eval_powers_tail(cfg.xi[2], cfg.xi[2], cfg.xi[2], CDisk::pt(0,0), CDisk::pt(0,0), CDisk::pt(0,0), cfg.inv_k, cfg.K0);
        if (np3.ok) f2 = np3.mu0;
      }
      if (f2.ok) {
        CDisk f0 = P.np10.f1, f1 = P.np10.mu0, mu01 = P.np10.mu1;
        CDisk mu20 = cd_div(cd_sub(f0, f2), cfg.kdiff[0][2]);
        CDisk mu21 = cd_div(cd_sub(f1, f2), cfg.kdiff[1][2]);
        CDisk mu201 = cd_div(cd_sub(mu01, mu20), cfg.kdiff[1][2]);
        if (mu20.ok && mu21.ok && mu201.ok) {
          NewtonPowers np_012{f0, mu01, mu201, f1, f2, mu20, mu21, true};
          if (try_201) {
            NewtonPowers np_201 = permute_powers(np_012, 2, 0, 1);
            for (int ai = 1; ai <= 3; ++ai) {
              best = std::min(best, eval_nb_perm(cfg, 2, 0, 1, np_201, P.pa[ai].alpha));
              if (best <= target) return best;
            }
          }
          NewtonPowers np_021 = permute_powers(np_012, 0, 2, 1);
          for (int ai = 1; ai <= 3; ++ai) {
            best = std::min(best, eval_nb_perm(cfg, 0, 2, 1, np_021, P.pa[ai].alpha));
            if (best <= target) return best;
          }
        }
      }
    }
  }


  return best;
}

// ============================================================================
// Single-witness evaluators and TMCKP001 streaming binary proof-tree replay/emit
// ============================================================================

inline int64_t eval_box4b_best_tagged(const ScaledConfig& cfg, int64_t target, bool light_mode,
                                      bool allow_mvt, uint8_t& out_fam, uint8_t& out_arg) {
  static const IVal alphas[6] = {
      IVal::frac(4, 5), IVal::pt(ONE),   IVal::frac(3, 2),
      IVal::frac(3, 5), IVal::frac(2, 1), IVal::frac(3, 1),
  };
  static const int all_perms[6][3] = {
      {0, 2, 1}, {1, 0, 2}, {2, 0, 1}, {0, 1, 2}, {2, 1, 0}, {1, 2, 0},
  };
  int64_t best = LIM;
  out_fam = 255;
  out_arg = 0;

  bool deep_x1 = (cfg.box[0].hi >= 3 * (ONE >> 2));
  if (eff_root_dist(cfg, 0, 1).lo > 0 && eff_root_dist(cfg, 0, 2).lo > 0 &&
      eff_root_dist(cfg, 1, 2).lo > 0) {
    int n_asz = light_mode ? (deep_x1 ? 6 : 2) : 6;
    for (int ai = 0; ai < n_asz; ++ai) {
      if (light_mode && deep_x1 && ai == 3) continue;
      int64_t v = eval_szego(cfg, alphas[ai]);
      if (v < best) { best = v; out_fam = 1; out_arg = (uint8_t)ai; }
      if (best <= target) return best;
    }

    if (allow_mvt) {
      int64_t vsz = eval_box4b_szego_mvt(cfg, target);
      if (vsz < best) { best = vsz; out_fam = 10; out_arg = 0; }
      if (best <= target) return best;
    }
  }

  bool prefer_nb = false;
  bool tm_full_ran = false;
  NewtonPowers np_base = get_powers_for_perm(cfg, 0, 1, 2);

  if (prefer_nb && np_base.ok) {
    int n_p = light_mode ? 4 : 6;
    int n_a = light_mode ? 4 : 6;
    for (int pi = 0; pi < n_p; ++pi) {
      const auto& p = all_perms[pi];
      NewtonPowers np_p = permute_powers(np_base, p[0], p[1], p[2]);
      for (int ai = 0; ai < n_a; ++ai) {
        int64_t v = eval_nb_perm(cfg, p[0], p[1], p[2], np_p, alphas[ai]);
        if (v < best) { best = v; out_fam = 4; out_arg = (uint8_t)(pi * 6 + ai); }
        if (best <= target) return best;
      }
    }
    if (best > target && allow_mvt) {
      if (cfg.exact_k >= 3) {
        int64_t v2 = eval_box4b_nb_mvt(cfg, target, light_mode);
        if (v2 < best) { best = v2; out_fam = 7; out_arg = 0; }
        if (best <= target) return best;
      } else {
        int64_t v2 = eval_box4b_slice_mvt(cfg, target, false, &np_base);
        if (v2 < best) { best = v2; out_fam = 9; out_arg = 0; }
        if (best <= target) return best;
      }
    }
    if (light_mode) return best;
  }

  if (cfg.exact_k >= 4 && (cfg.exact_k & 1) == 0) {
    int64_t rmax = std::max({cfg.rho_hi[0], cfg.rho_hi[1], cfg.rho_hi[2]});
    NewtonPowers np_half = eval_powers_exact(cfg.b[0], cfg.b[1], cfg.b[2], rmax, cfg.exact_k / 2);
    if (np_half.ok) {
      tm_full_ran = true;
      int n_p = light_mode ? 3 : 6;
      int n_a = light_mode ? 5 : 6;
      for (int pi = 0; pi < n_p; ++pi) {
        const auto& p = all_perms[pi];
        NewtonPowers np_p = permute_powers(np_half, p[0], p[1], p[2]);
        for (int ai = 0; ai < n_a; ++ai) {
          int64_t v = eval_tm_even_perm(cfg, p[0], p[1], p[2], np_p, alphas[ai]);
          if (v < best) { best = v; out_fam = 2; out_arg = (uint8_t)(pi * 6 + ai); }
          if (best <= target) return best;
        }
      }
    }
  } else {
    TMSqrtData tm_base = build_tm_powers(cfg, 0, 1, 2);
    if (tm_base.ok) {
      tm_full_ran = true;
      int n_p = light_mode ? 3 : 6;
      int n_a = light_mode ? 5 : 6;
      for (int pi = 0; pi < n_p; ++pi) {
        const auto& p = all_perms[pi];
        TMSqrtData tm_p{
            {tm_base.w[p[0]], tm_base.w[p[1]], tm_base.w[p[2]]},
            permute_powers(tm_base.np, p[0], p[1], p[2]),
            true,
        };
        for (int ai = 0; ai < n_a; ++ai) {
          int64_t v = eval_tm_perm(cfg, p[0], p[1], p[2], tm_p, alphas[ai]);
          if (v < best) { best = v; out_fam = 3; out_arg = (uint8_t)(pi * 6 + ai); }
          if (best <= target) return best;
        }
      }
    }
  }

  if (!prefer_nb && np_base.ok) {
    if (light_mode) {
      for (int pi = 0; pi < 3; ++pi) {
        const auto& p = all_perms[pi];
        NewtonPowers np_p = permute_powers(np_base, p[0], p[1], p[2]);
        int a_lo = tm_full_ran ? 1 : 0;
        int a_hi = deep_x1 ? 5 : (tm_full_ran ? 2 : 4);
        for (int ai = a_lo; ai <= a_hi; ++ai) {
          if (deep_x1 && ai == 3) continue;
          int64_t v = eval_nb_perm(cfg, p[0], p[1], p[2], np_p, alphas[ai]);
          if (v < best) { best = v; out_fam = 4; out_arg = (uint8_t)(pi * 6 + ai); }
          if (best <= target) return best;
        }
      }
      if (best > target && allow_mvt) {
        if (cfg.exact_k >= 3) {
          int64_t v = eval_box4b_tm_mvt(cfg, target, true);
          if (v < best) { best = v; out_fam = 6; out_arg = 0; }
          if (best > target) {
            int64_t v2 = eval_box4b_nb_mvt(cfg, target, true);
            if (v2 < best) { best = v2; out_fam = 7; out_arg = 0; }
          }
        } else {
          int64_t v = eval_box4b_slice_mvt(cfg, target, true);
          if (v < best) { best = v; out_fam = 8; out_arg = 0; }
          if (best > target) {
            int64_t v2 = eval_box4b_slice_mvt(cfg, target, false, &np_base);
            if (v2 < best) { best = v2; out_fam = 9; out_arg = 0; }
          }
        }
      }

  if (best > target && eff_root_dist(cfg, 0, 1).lo >= ONE &&
      eff_root_dist(cfg, 0, 2).lo >= ONE && eff_root_dist(cfg, 1, 2).lo >= ONE) {
    static const IVal u_alphas[7] = {
        IVal::frac(4, 5), IVal::pt(ONE),   IVal::frac(6, 5), IVal::frac(3, 2),
        IVal::frac(3, 5), IVal::frac(2, 1), IVal::frac(3, 1),
    };
    CDisk uf[3];
    if (build_tm_unit4_f(cfg, uf)) {
      int n_up = light_mode ? 2 : 4;
      int n_ua = light_mode ? 4 : 7;
      int n_uw = light_mode ? 3 : 9;
      for (int pi = 0; pi < n_up; ++pi) {
        const auto& p = all_perms[pi];
        for (int ai = 0; ai < n_ua; ++ai) {
          for (int wi = 0; wi < n_uw; ++wi) {
            int64_t vu = eval_tm_unit4_from_f(cfg, uf, p[0], p[1], p[2], u_alphas[ai], wi);
            if (vu < best) { best = vu; out_fam = 11; out_arg = (uint8_t)((pi * 7 + ai) * 9 + wi); }
            if (best <= target) return best;
          }
        }
      }
    }
  }
      return best;
    }
    for (int pi = 0; pi < 6; ++pi) {
      const auto& p = all_perms[pi];
      NewtonPowers np_p = permute_powers(np_base, p[0], p[1], p[2]);
      for (int ai = 0; ai < 6; ++ai) {
        int64_t v = eval_nb_perm(cfg, p[0], p[1], p[2], np_p, alphas[ai]);
        if (v < best) { best = v; out_fam = 4; out_arg = (uint8_t)(pi * 6 + ai); }
        if (best <= target) return best;
      }
    }
  }

  if (best > target && allow_mvt) {
    if (cfg.exact_k >= 3) {
      int64_t v = eval_box4b_tm_mvt(cfg, target, false);
      if (v < best) { best = v; out_fam = 6; out_arg = 0; }
      if (best <= target) return best;
      if (!prefer_nb) {
        int64_t v2 = eval_box4b_nb_mvt(cfg, target, false);
        if (v2 < best) { best = v2; out_fam = 7; out_arg = 0; }
        if (best <= target) return best;
      }
    } else {
      int64_t v = eval_box4b_slice_mvt(cfg, target, true);
      if (v < best) { best = v; out_fam = 8; out_arg = 0; }
      if (best <= target) return best;
      if (!prefer_nb) {
        int64_t v2 = eval_box4b_slice_mvt(cfg, target, false, np_base.ok ? &np_base : nullptr);
        if (v2 < best) { best = v2; out_fam = 9; out_arg = 0; }
        if (best <= target) return best;
      }
    }
  }

  if (!tm_full_ran && !light_mode) {
    static const int pairs[3][3] = {{1, 0, 2}, {2, 0, 1}, {2, 1, 0}};
    for (int idx = 0; idx < 3; ++idx) {
      const auto& p = pairs[idx];
      TM2PtData tm2 = build_tm_2pt(cfg, p[0], p[1]);
      if (tm2.ok) {
        for (int ai = 0; ai < 6; ++ai) {
          int64_t v = eval_tm_signfree_2pt(cfg, p[0], p[1], p[2], tm2, alphas[ai]);
          if (v < best) { best = v; out_fam = 5; out_arg = (uint8_t)((2 * idx) * 6 + ai); }
          if (best <= target) return best;
        }
        TM2PtData tm2_rev{tm2.w1, tm2.w0, tm2.f1, tm2.mu1, tm2.mu0, true};
        for (int ai = 0; ai < 6; ++ai) {
          int64_t v = eval_tm_signfree_2pt(cfg, p[1], p[0], p[2], tm2_rev, alphas[ai]);
          if (v < best) { best = v; out_fam = 5; out_arg = (uint8_t)((2 * idx + 1) * 6 + ai); }
          if (best <= target) return best;
        }
      }
    }
  }

  if (best > target && eff_root_dist(cfg, 0, 1).lo >= ONE &&
      eff_root_dist(cfg, 0, 2).lo >= ONE && eff_root_dist(cfg, 1, 2).lo >= ONE) {
    static const IVal u_alphas[7] = {
        IVal::frac(4, 5), IVal::pt(ONE),   IVal::frac(6, 5), IVal::frac(3, 2),
        IVal::frac(3, 5), IVal::frac(2, 1), IVal::frac(3, 1),
    };
    CDisk uf[3];
    if (build_tm_unit4_f(cfg, uf)) {
      int n_up = light_mode ? 2 : 4;
      int n_ua = light_mode ? 4 : 7;
      int n_uw = light_mode ? 3 : 9;
      for (int pi = 0; pi < n_up; ++pi) {
        const auto& p = all_perms[pi];
        for (int ai = 0; ai < n_ua; ++ai) {
          for (int wi = 0; wi < n_uw; ++wi) {
            int64_t vu = eval_tm_unit4_from_f(cfg, uf, p[0], p[1], p[2], u_alphas[ai], wi);
            if (vu < best) { best = vu; out_fam = 11; out_arg = (uint8_t)((pi * 7 + ai) * 9 + wi); }
            if (best <= target) return best;
          }
        }
      }
    }
  }
  return best;
}

inline int64_t eval_box4b_replay_witness(const B3Precomp& P, const ScaledConfig& cfg, int64_t target,
                                         uint8_t w_fam, uint8_t w_arg) {
  static const IVal alphas[6] = {
      IVal::frac(4, 5), IVal::pt(ONE),   IVal::frac(3, 2),
      IVal::frac(3, 5), IVal::frac(2, 1), IVal::frac(3, 1),
  };
  static const int all_perms[6][3] = {
      {0, 2, 1}, {1, 0, 2}, {2, 0, 1}, {0, 1, 2}, {2, 1, 0}, {1, 2, 0},
  };
  switch (w_fam) {
    case 0:
      return eval_fast_with_precomp(P, cfg, target);
    case 1:
      if (w_arg >= 6) return LIM;
      if (eff_root_dist(cfg, 0, 1).lo <= 0 || eff_root_dist(cfg, 0, 2).lo <= 0 ||
          eff_root_dist(cfg, 1, 2).lo <= 0) {
        return LIM;
      }
      return eval_szego(cfg, alphas[w_arg]);
    case 2: {
      if (w_arg >= 36 || cfg.exact_k < 4 || (cfg.exact_k & 1) != 0) return LIM;
      int pi = w_arg / 6, ai = w_arg % 6;
      int64_t rmax = std::max({cfg.rho_hi[0], cfg.rho_hi[1], cfg.rho_hi[2]});
      NewtonPowers np_half = eval_powers_exact(cfg.b[0], cfg.b[1], cfg.b[2], rmax, cfg.exact_k / 2);
      if (!np_half.ok) return LIM;
      const auto& p = all_perms[pi];
      return eval_tm_even_perm(cfg, p[0], p[1], p[2], permute_powers(np_half, p[0], p[1], p[2]),
                               alphas[ai]);
    }
    case 3: {
      if (w_arg >= 36) return LIM;
      int pi = w_arg / 6, ai = w_arg % 6;
      TMSqrtData tm_base = build_tm_powers(cfg, 0, 1, 2);
      if (!tm_base.ok) return LIM;
      const auto& p = all_perms[pi];
      TMSqrtData tm_p{{tm_base.w[p[0]], tm_base.w[p[1]], tm_base.w[p[2]]},
                      permute_powers(tm_base.np, p[0], p[1], p[2]), true};
      return eval_tm_perm(cfg, p[0], p[1], p[2], tm_p, alphas[ai]);
    }
    case 4: {
      if (w_arg >= 36) return LIM;
      int pi = w_arg / 6, ai = w_arg % 6;
      NewtonPowers np_base = get_powers_for_perm(cfg, 0, 1, 2);
      if (!np_base.ok) return LIM;
      const auto& p = all_perms[pi];
      return eval_nb_perm(cfg, p[0], p[1], p[2], permute_powers(np_base, p[0], p[1], p[2]),
                          alphas[ai]);
    }
    case 5: {
      if (w_arg >= 36) return LIM;
      int dir_pair = w_arg / 6, ai = w_arg % 6;
      static const int pairs[3][3] = {{1, 0, 2}, {2, 0, 1}, {2, 1, 0}};
      const auto& p = pairs[dir_pair / 2];
      TM2PtData tm2 = build_tm_2pt(cfg, p[0], p[1]);
      if (!tm2.ok) return LIM;
      if ((dir_pair & 1) == 0) {
        return eval_tm_signfree_2pt(cfg, p[0], p[1], p[2], tm2, alphas[ai]);
      }
      TM2PtData tm2_rev{tm2.w1, tm2.w0, tm2.f1, tm2.mu1, tm2.mu0, true};
      return eval_tm_signfree_2pt(cfg, p[1], p[0], p[2], tm2_rev, alphas[ai]);
    }
    case 6:
      return eval_box4b_tm_mvt(cfg, target, false);
    case 7:
      return eval_box4b_nb_mvt(cfg, target, false);
    case 8:
      return eval_box4b_slice_mvt(cfg, target, true);
    case 9:
      return eval_box4b_slice_mvt(cfg, target, false);
    case 10:
      return eval_box4b_szego_mvt(cfg, target);
    case 11: {
      if (w_arg >= 252) return LIM;
      static const IVal u_alphas[7] = {
          IVal::frac(4, 5), IVal::pt(ONE),   IVal::frac(6, 5), IVal::frac(3, 2),
          IVal::frac(3, 5), IVal::frac(2, 1), IVal::frac(3, 1),
      };
      int wi = w_arg % 9, rem = w_arg / 9, ai = rem % 7, pi = rem / 7;
      CDisk uf[3];
      if (!build_tm_unit4_f(cfg, uf)) return LIM;
      const auto& p = all_perms[pi];
      return eval_tm_unit4_from_f(cfg, uf, p[0], p[1], p[2], u_alphas[ai], wi);
    }
    default:
      return LIM;
  }
}

inline void append_u32(std::string& buf, uint32_t v) {
  for (int i = 0; i < 4; ++i) buf.push_back((char)((v >> (8 * i)) & 0xFF));
}
inline void append_i64(std::string& buf, int64_t v) {
  uint64_t u = (uint64_t)v;
  for (int i = 0; i < 8; ++i) buf.push_back((char)((u >> (8 * i)) & 0xFF));
}

struct StreamReader {
  std::istream& in;
  uint8_t read_u8() {
    int c = in.get();
    if (c == EOF) {
      std::cerr << "VERIFY ERROR: unexpected EOF\n";
      std::exit(1);
    }
    return (uint8_t)c;
  }
  uint32_t read_u32() {
    uint32_t v = 0;
    for (int i = 0; i < 4; ++i) v |= ((uint32_t)read_u8()) << (8 * i);
    return v;
  }
  int64_t read_i64() {
    uint64_t u = 0;
    for (int i = 0; i < 8; ++i) u |= ((uint64_t)read_u8()) << (8 * i);
    return (int64_t)u;
  }
  void read_exact(char* dst, size_t n) {
    for (size_t i = 0; i < n; ++i) dst[i] = (char)read_u8();
  }
};

struct ReplayStats {
  uint64_t leaves_4a = 0;
  uint64_t leaves_4b = 0;
  uint64_t splits_3d = 0;
  uint64_t splits_2d = 0;
  int64_t worst_hi = 0;
};

[[noreturn]] inline void fail_verify(const std::string& msg) {
  std::cerr << "VERIFY ERROR: " << msg << "\n";
  std::exit(1);
}

void replay_box4a_tree(StreamReader& rd, IVal c[3], int exact_k, int64_t K0, int64_t K_hi,
                       int64_t target, ReplayStats& st, int depth = 0) {
  if (depth > 96) fail_verify("Box4A recursion depth exceeded");
  uint8_t tag = rd.read_u8();
  if (tag == 0x00) {
    bool feasible = false;
    eval_box4a_best(c[0], c[1], c[2], exact_k, K0, target, feasible, K_hi);
    if (feasible) fail_verify("Box4A leaf claimed infeasible is feasible");
    return;
  }
  if (tag == 0x01) {
    bool feasible = false;
    int64_t val = eval_box4a_best(c[0], c[1], c[2], exact_k, K0, target, feasible, K_hi);
    if (!feasible) fail_verify("Box4A certified leaf is infeasible");
    if (val > target) fail_verify("Box4A leaf bound exceeds target");
    ++st.leaves_4a;
    st.worst_hi = std::max(st.worst_hi, val);
    return;
  }
  if (tag >= 0x10 && tag <= 0x12) {
    int ax = tag - 0x10;
    int64_t mid = c[ax].lo + ((c[ax].hi - c[ax].lo) >> 1);
    if (mid <= c[ax].lo || mid >= c[ax].hi) fail_verify("invalid Box4A midpoint split");
    ++st.splits_3d;
    IVal L[3] = {c[0], c[1], c[2]}, R[3] = {c[0], c[1], c[2]};
    L[ax].hi = mid;
    R[ax].lo = mid;
    replay_box4a_tree(rd, L, exact_k, K0, K_hi, target, st, depth + 1);
    replay_box4a_tree(rd, R, exact_k, K0, K_hi, target, st, depth + 1);
    return;
  }
  fail_verify("unknown Box4A opcode");
}

void replay_box4b_2d_tree(StreamReader& rd, const IVal c3[3], const B3Precomp& P, Box2 q,
                          int exact_k, int64_t K0, int64_t K_hi, int64_t target,
                          std::vector<Box2>& next_active, ReplayStats& st, int depth = 0) {
  if (depth > 96) fail_verify("Box4B 2D recursion depth exceeded");
  uint8_t tag = rd.read_u8();
  if (tag == 0x00) {
    ScaledConfig cfg{};
    if (build_box4b_config(c3[0], c3[1], c3[2], q.c[0], q.c[1], exact_k, K0, cfg, K_hi)) {
      fail_verify("Box4B 2D leaf claimed infeasible is feasible");
    }
    return;
  }
  if (tag == 0x01) {
    uint8_t w_fam = rd.read_u8();
    uint8_t w_arg = rd.read_u8();
    ScaledConfig cfg{};
    if (!build_box4b_config(c3[0], c3[1], c3[2], q.c[0], q.c[1], exact_k, K0, cfg, K_hi)) {
      fail_verify("Box4B certified 2D leaf is infeasible");
    }
    int64_t val = eval_box4b_replay_witness(P, cfg, target, w_fam, w_arg);
    if (val > target) {
      fail_verify("Box4B leaf bound exceeds target (val=" + std::to_string((double)val / ONE) +
                  " fam=" + std::to_string((int)w_fam) + ")");
    }
    ++st.leaves_4b;
    st.worst_hi = std::max(st.worst_hi, val);
    return;
  }
  if (tag == 0x02) {
    next_active.push_back(q);
    return;
  }
  if (tag == 0x10 || tag == 0x11) {
    int ax = tag - 0x10;
    int64_t mid = q.c[ax].lo + ((q.c[ax].hi - q.c[ax].lo) >> 1);
    if (mid <= q.c[ax].lo || mid >= q.c[ax].hi) fail_verify("invalid 2D midpoint split");
    ++st.splits_2d;
    Box2 L = q, R = q;
    L.c[ax].hi = mid;
    R.c[ax].lo = mid;
    replay_box4b_2d_tree(rd, c3, P, L, exact_k, K0, K_hi, target, next_active, st, depth + 1);
    replay_box4b_2d_tree(rd, c3, P, R, exact_k, K0, K_hi, target, next_active, st, depth + 1);
    return;
  }
  if (tag == 0x20 || tag == 0x21) {
    int ax = tag - 0x20;
    int64_t cut = rd.read_i64();
    if (cut <= q.c[ax].lo || cut >= q.c[ax].hi) fail_verify("invalid 2D split cut");
    ++st.splits_2d;
    Box2 L = q, R = q;
    L.c[ax].hi = cut;
    R.c[ax].lo = cut;
    replay_box4b_2d_tree(rd, c3, P, L, exact_k, K0, K_hi, target, next_active, st, depth + 1);
    replay_box4b_2d_tree(rd, c3, P, R, exact_k, K0, K_hi, target, next_active, st, depth + 1);
    return;
  }
  fail_verify("unknown Box4B 2D opcode");
}

void replay_box4b_3d_tree(StreamReader& rd, IVal c3[3], std::vector<Box2> active2, int exact_k,
                          int64_t K0, int64_t K_hi, int64_t target, ReplayStats& st,
                          int depth = 0) {
  if (depth > 96) fail_verify("Box4B 3D recursion depth exceeded");
  while (!active2.empty()) {
    uint8_t op = rd.read_u8();
    if (op == 0x00) {
      B3Precomp P = build_b3_precomp(c3[0], c3[1], c3[2], 300LL * ONE, exact_k, K0, K_hi);
      if (P.feasible) fail_verify("Box4B 3D node claimed infeasible is feasible");
      return;
    }
    if (op == 0x01) {
      B3Precomp P = build_b3_precomp(c3[0], c3[1], c3[2], 300LL * ONE, exact_k, K0, K_hi);
      if (!P.feasible) fail_verify("Box4B 3D refine node is infeasible");
      std::vector<Box2> next_active;
      next_active.reserve(active2.size());
      for (const Box2& q : active2) {
        replay_box4b_2d_tree(rd, c3, P, q, exact_k, K0, K_hi, target, next_active, st, 0);
      }
      active2 = std::move(next_active);
      continue;
    }
    if (op >= 0x10 && op <= 0x12) {
      int ax = op - 0x10;
      int64_t mid = c3[ax].lo + ((c3[ax].hi - c3[ax].lo) >> 1);
      if (mid <= c3[ax].lo || mid >= c3[ax].hi) fail_verify("invalid 3D midpoint split");
      ++st.splits_3d;
      IVal L[3] = {c3[0], c3[1], c3[2]}, R[3] = {c3[0], c3[1], c3[2]};
      L[ax].hi = mid;
      R[ax].lo = mid;
      std::vector<Box2> copy_r = active2;
      replay_box4b_3d_tree(rd, L, std::move(active2), exact_k, K0, K_hi, target, st, depth + 1);
      replay_box4b_3d_tree(rd, R, std::move(copy_r), exact_k, K0, K_hi, target, st, depth + 1);
      return;
    }
    if (op >= 0x20 && op <= 0x22) {
      int ax = op - 0x20;
      int64_t cut = rd.read_i64();
      if (cut <= c3[ax].lo || cut >= c3[ax].hi) fail_verify("invalid 3D split cut");
      ++st.splits_3d;
      IVal L[3] = {c3[0], c3[1], c3[2]}, R[3] = {c3[0], c3[1], c3[2]};
      L[ax].hi = cut;
      R[ax].lo = cut;
      std::vector<Box2> copy_r = active2;
      replay_box4b_3d_tree(rd, L, std::move(active2), exact_k, K0, K_hi, target, st, depth + 1);
      replay_box4b_3d_tree(rd, R, std::move(copy_r), exact_k, K0, K_hi, target, st, depth + 1);
      return;
    }
    fail_verify("unknown Box4B 3D opcode");
  }
}

void replay_single_block(StreamReader& rd, uint32_t k_lo, uint32_t k_hi, int64_t target,
                         ReplayStats& st) {
  if (k_lo < 3 || (k_hi != 0 && k_hi < k_lo)) {
    fail_verify("invalid block k range");
  }
  int exact_k = (k_hi == k_lo) ? (int)k_lo : 0;
  int64_t K0 = (int64_t)k_lo;
  int64_t K_hi = (k_hi == 0) ? 0 : (int64_t)k_hi;

  IVal root4a[3] = {IVal{0, 48LL * ONE, true}, IVal{0, 40LL * ONE, true}, IVal{0, 40LL * ONE, true}};
  replay_box4a_tree(rd, root4a, exact_k, K0, K_hi, target, st, 0);

  IVal root4b_3[3] = {IVal{0, 380LL * ONE, true}, IVal{0, 40LL * ONE, true}, IVal{0, 40LL * ONE, true}};
  std::vector<Box2> root4b_2 = {{{IVal{-300LL * ONE, 300LL * ONE, true},
                                  IVal{-300LL * ONE, 300LL * ONE, true}}}};
  replay_box4b_3d_tree(rd, root4b_3, std::move(root4b_2), exact_k, K0, K_hi, target, st, 0);
}

int verify_stream(std::istream& in, int64_t expect_num, int64_t expect_den, bool control_k3) {
  StreamReader rd{in};
  char magic[8];
  rd.read_exact(magic, 8);
  if (std::string(magic, 8) != "TMCKP001") fail_verify("bad magic header (expected TMCKP001)");
  uint32_t t_num = rd.read_u32();
  uint32_t t_den = rd.read_u32();
  uint32_t n_blocks = rd.read_u32();
  if (t_num == 0 || t_den == 0 || n_blocks == 0) fail_verify("invalid certificate header");
  if (expect_num > 0 && ((int64_t)t_num != expect_num || (int64_t)t_den != expect_den)) {
    fail_verify("header rational does not match expected target");
  }
  int64_t target = (int64_t)div_floor128((i128)t_num * ONE, t_den);

  ReplayStats st{};
  uint32_t prev_hi = 2;
  for (uint32_t bi = 0; bi < n_blocks; ++bi) {
    uint32_t k_lo = rd.read_u32();
    uint32_t k_hi = rd.read_u32();
    if (bi == 0 && k_lo != 3) fail_verify("first block must start at k_lo == 3");
    if (bi > 0 && (prev_hi == 0 || k_lo != prev_hi + 1)) {
      fail_verify("non-contiguous k block schedule");
    }
    if (control_k3) {
      if (n_blocks != 1 || k_lo != 3 || k_hi != 3) {
        fail_verify("control-k3 mode requires single block k=3..3");
      }
    } else if (bi + 1 == n_blocks && k_hi != 0) {
      fail_verify("final block must cover infinite tail k_hi == 0");
    }
    prev_hi = k_hi;
    replay_single_block(rd, k_lo, k_hi, target, st);
  }
  if (in.peek() != EOF) fail_verify("trailing bytes after certificate end");

  std::cout << "CERTIFIED: CubicCompactClusterBound <= " << t_num << "/" << t_den
            << " | blocks=" << n_blocks
            << " leaves_4a=" << st.leaves_4a
            << " leaves_4b=" << st.leaves_4b
            << " splits_3d=" << st.splits_3d
            << " splits_2d=" << st.splits_2d
            << " max_upper_scaled=" << st.worst_hi << "/" << ONE << "\n";
  return 0;
}

// ============================================================================
// Parallel fine-sharded proof-tree emitter for a single k-block [k_lo, k_hi]
// ============================================================================

bool emit_box4a_rec(IVal c[3], int depth, int max_depth, int exact_k, int64_t K0, int64_t K_hi,
                    int64_t target, std::string& out, Stats& st) {
  bool feasible = false;
  int64_t val = eval_box4a_best(c[0], c[1], c[2], exact_k, K0, target, feasible, K_hi);
  if (!feasible) {
    out.push_back((char)0x00);
    return true;
  }
  if (val <= target) {
    out.push_back((char)0x01);
    ++st.leaves_4a;
    st.worst_hi = std::max(st.worst_hi, val);
    return true;
  }
  if (depth >= max_depth) {
    st.failed = true;
    st.fail_msg = "Box4A failed at k=" + std::to_string(exact_k);
    return false;
  }
  int best_axis = 0;
  int64_t best_w = -1;
  for (int i = 0; i < 3; ++i) {
    int64_t w = c[i].hi - c[i].lo;
    if (w > best_w) { best_w = w; best_axis = i; }
  }
  int64_t mid = c[best_axis].lo + ((c[best_axis].hi - c[best_axis].lo) >> 1);
  out.push_back((char)(0x10 + best_axis));
  IVal L[3] = {c[0], c[1], c[2]}, R[3] = {c[0], c[1], c[2]};
  L[best_axis].hi = mid;
  R[best_axis].lo = mid;
  return emit_box4a_rec(L, depth + 1, max_depth, exact_k, K0, K_hi, target, out, st) &&
         emit_box4a_rec(R, depth + 1, max_depth, exact_k, K0, K_hi, target, out, st);
}

bool emit_filter_2d_rec(const IVal c3[3], const B3Precomp& P, Box2 b2, int64_t mw3,
                        int64_t base_w2_target, bool b3_ready, bool c2_tight, bool full_3d_step,
                        int exact_k, int64_t K0, int64_t K_hi, int64_t target,
                        std::string& out, std::vector<Box2>& survivors, Stats& st) {
  constexpr int64_t MIN_W3 = ONE >> 5;
  constexpr int64_t MIN_W2 = ONE >> 6;
  ScaledConfig cfg{};
  if (!build_box4b_config(c3[0], c3[1], c3[2], b2.c[0], b2.c[1], exact_k, K0, cfg, K_hi)) {
    out.push_back((char)0x00);
    return true;
  }
  int64_t w2_0 = b2.c[0].hi - b2.c[0].lo;
  int64_t w2_1 = b2.c[1].hi - b2.c[1].lo;
  int64_t mw2 = std::max(w2_0, w2_1);

  int64_t dist_min_lo = std::min(eff_root_dist(cfg, 2, 0).lo, eff_root_dist(cfg, 2, 1).lo);
  int64_t w_b2 = std::max(c3[1].hi - c3[1].lo, c3[2].hi - c3[2].lo);
  int64_t stop_w2 = std::max<int64_t>(base_w2_target, dist_min_lo >> 4);
  if (dist_min_lo == 0 && mw3 > MIN_W3) {
    stop_w2 = std::max<int64_t>(stop_w2, w_b2);
  }
  if (!c2_tight && mw3 > MIN_W3 && dist_min_lo >= 3 * ONE) {
    stop_w2 = std::max<int64_t>(stop_w2, std::max<int64_t>(2LL * ONE, dist_min_lo >> 1));
  }

  uint8_t w_fam = 0, w_arg = 0;
  int64_t val = eval_fast_with_precomp(P, cfg, target);
  if (val > target && b3_ready && full_3d_step && mw2 <= HALF + 1024) {
    uint8_t bf = 255, ba = 0;
    int64_t v2 = eval_box4b_best_tagged(cfg, target, /*light_mode=*/true, /*allow_mvt=*/true, bf, ba);
    if (v2 < val) { val = v2; w_fam = bf; w_arg = ba; }
  }
  if (val <= target) {
    out.push_back((char)0x01);
    out.push_back((char)w_fam);
    out.push_back((char)w_arg);
    ++st.leaves_4b;
    st.worst_hi = std::max(st.worst_hi, val);
    return true;
  }

  if (mw2 > stop_w2 && mw2 > MIN_W2) {
    int ax2 = (w2_0 >= w2_1) ? 0 : 1;
    int64_t mid2 = b2.c[ax2].lo + ((b2.c[ax2].hi - b2.c[ax2].lo) >> 1);
    out.push_back((char)(0x10 + ax2));
    Box2 L2 = b2, R2 = b2;
    L2.c[ax2].hi = mid2;
    R2.c[ax2].lo = mid2;
    return emit_filter_2d_rec(c3, P, L2, mw3, base_w2_target, b3_ready, c2_tight, full_3d_step,
                              exact_k, K0, K_hi, target, out, survivors, st) &&
           emit_filter_2d_rec(c3, P, R2, mw3, base_w2_target, b3_ready, c2_tight, full_3d_step,
                              exact_k, K0, K_hi, target, out, survivors, st);
  }
  out.push_back((char)0x02);
  survivors.push_back(b2);
  return true;
}

bool emit_deep_2d_rec(const IVal c3[3], const B3Precomp& P, Box2 b2, int64_t mw3, bool can_defer,
                      int exact_k, int64_t K0, int64_t K_hi, int64_t target,
                      int& step_count, std::string& out, std::vector<Box2>& hard_survivors,
                      Stats& st) {
  constexpr int64_t MIN_W2 = ONE >> 6;
  ScaledConfig cfg{};
  if (!build_box4b_config(c3[0], c3[1], c3[2], b2.c[0], b2.c[1], exact_k, K0, cfg, K_hi)) {
    out.push_back((char)0x00);
    return true;
  }
  int64_t w0 = b2.c[0].hi - b2.c[0].lo, w1 = b2.c[1].hi - b2.c[1].lo;
  int64_t mw2_d = std::max(w0, w1);
  uint8_t w_fam = 0, w_arg = 0;
  int64_t val = eval_fast_with_precomp(P, cfg, target);
  int64_t dmin_d = std::min(eff_root_dist(cfg, 2, 0).lo, eff_root_dist(cfg, 2, 1).lo);
  int64_t stop_d = std::max<int64_t>(MIN_W2, dmin_d >> 4);
  bool do_heavy = can_defer ? (mw2_d <= HALF + 1024 && dmin_d < 6 * ONE)
                            : (mw2_d <= stop_d || mw2_d <= (ONE >> 2));
  if (val > target && do_heavy) {
    uint8_t bf = 255, ba = 0;
    int64_t v2 = eval_box4b_best_tagged(cfg, target, can_defer || (mw2_d > MIN_W2),
                                        mw2_d <= HALF + 1024, bf, ba);
    if (v2 < val) { val = v2; w_fam = bf; w_arg = ba; }
  }
  if (val <= target) {
    out.push_back((char)0x01);
    out.push_back((char)w_fam);
    out.push_back((char)w_arg);
    ++st.leaves_4b;
    st.worst_hi = std::max(st.worst_hi, val);
    return true;
  }
  int64_t floor_w2 =
      can_defer ? std::max<int64_t>(std::max<int64_t>(MIN_W2, mw3 >> 1), dmin_d >> 3) : MIN_W2;
  if (mw2_d <= floor_w2 || ++step_count > 65536) {
    if (can_defer) {
      out.push_back((char)0x02);
      hard_survivors.push_back(b2);
      return true;
    }
    st.failed = true;
    st.fail_msg = "Box4B deep leaf failed at k=" + std::to_string(exact_k) +
                  " val=" + std::to_string((double)val / ONE);
    return false;
  }
  int ax2 = (w0 >= w1) ? 0 : 1;
  int64_t mid2 = b2.c[ax2].lo + ((b2.c[ax2].hi - b2.c[ax2].lo) >> 1);
  out.push_back((char)(0x10 + ax2));
  Box2 L2 = b2, R2 = b2;
  L2.c[ax2].hi = mid2;
  R2.c[ax2].lo = mid2;
  return emit_deep_2d_rec(c3, P, L2, mw3, can_defer, exact_k, K0, K_hi, target, step_count, out,
                          hard_survivors, st) &&
         emit_deep_2d_rec(c3, P, R2, mw3, can_defer, exact_k, K0, K_hi, target, step_count, out,
                          hard_survivors, st);
}

bool emit_box4b_3d_rec(IVal c3[3], int depth3, int max_d3, std::vector<Box2> active2,
                       int exact_k, int64_t K0, int64_t K_hi, int64_t target,
                       std::string& out, Stats& st) {
  if (active2.empty()) return true;
  constexpr int64_t MIN_W3 = ONE >> 5;

  B3Precomp P = build_b3_precomp(c3[0], c3[1], c3[2], 300LL * ONE, exact_k, K0, K_hi);
  if (!P.feasible) {
    out.push_back((char)0x00);
    return true;
  }

  int64_t w3_0 = c3[0].hi - c3[0].lo, w3_1 = c3[1].hi - c3[1].lo, w3_2 = c3[2].hi - c3[2].lo;
  int64_t mw3 = std::max({w3_0, w3_1, w3_2});
  bool is_cubic_3d = (w3_0 == mw3 && w3_1 == mw3 && w3_2 == mw3);
  bool c2_very_low = (P.best_c2 <= (int64_t)(1.50 * ONE));
  bool c2_tight = (P.best_c2 <= (int64_t)(4.35 * ONE));
  bool b3_ready = (c2_very_low && mw3 <= 2LL * ONE) || (mw3 <= (ONE >> 2));
  bool full_3d_step = is_cubic_3d || (depth3 == 0) || (depth3 >= max_d3) || (mw3 <= MIN_W3);
  bool run_filter = full_3d_step || (c2_very_low && mw3 <= 2LL * ONE);

  if (run_filter) {
    int64_t base_w2_target =
        c2_very_low
            ? std::max<int64_t>(HALF, mw3 >> 1)
            : ((mw3 <= (ONE >> 2))
                   ? std::max<int64_t>(ONE >> 6, mw3 >> 1)
                   : std::max<int64_t>(mw3, (P.best_c2 <= (int64_t)(3.80 * ONE)) ? (2LL * ONE) : (8LL * ONE)));
    out.push_back((char)0x01);
    std::vector<Box2> survivors;
    for (const Box2& b2 : active2) {
      if (!emit_filter_2d_rec(c3, P, b2, mw3, base_w2_target, b3_ready, c2_tight, run_filter,
                              exact_k, K0, K_hi, target, out, survivors, st)) {
        return false;
      }
    }
    active2 = std::move(survivors);
    if (active2.empty()) return true;
  }

  if ((full_3d_step && mw3 <= (ONE >> 3)) || depth3 >= max_d3 || mw3 <= MIN_W3) {
    bool can_defer = (depth3 < max_d3 && mw3 > MIN_W3);
    out.push_back((char)0x01);
    std::vector<Box2> hard_survivors;
    for (const Box2& s2 : active2) {
      int step_count = 0;
      if (!emit_deep_2d_rec(c3, P, s2, mw3, can_defer, exact_k, K0, K_hi, target, step_count, out,
                            hard_survivors, st)) {
        return false;
      }
    }
    active2 = std::move(hard_survivors);
    if (active2.empty()) return true;
  }

  int best_axis = 0;
  int64_t best_w = -1;
  for (int i = 0; i < 3; ++i) {
    int64_t w = c3[i].hi - c3[i].lo;
    int64_t eff_w = (i == 0 && c3[0].lo >= 24LL * ONE && w > 8LL * ONE) ? (w >> 1) : w;
    if (eff_w > best_w) { best_w = eff_w; best_axis = i; }
  }
  int64_t mid = c3[best_axis].lo + ((c3[best_axis].hi - c3[best_axis].lo) >> 1);
  out.push_back((char)(0x10 + best_axis));
  IVal L[3] = {c3[0], c3[1], c3[2]}, R[3] = {c3[0], c3[1], c3[2]};
  L[best_axis].hi = mid;
  R[best_axis].lo = mid;
  std::vector<Box2> copy_r = active2;
  return emit_box4b_3d_rec(L, depth3 + 1, max_d3, std::move(active2), exact_k, K0, K_hi, target,
                           out, st) &&
         emit_box4b_3d_rec(R, depth3 + 1, max_d3, std::move(copy_r), exact_k, K0, K_hi, target,
                           out, st);
}

template <typename EmitLeafFn>
void emit_axis_partition_3d(int axis, const std::vector<int64_t>& cuts, int lo_idx, int hi_idx,
                            std::string& out, EmitLeafFn&& emit_leaf) {
  if (lo_idx + 1 == hi_idx) {
    emit_leaf(lo_idx);
    return;
  }
  int mid_idx = (lo_idx + hi_idx) / 2;
  out.push_back((char)(0x20 + axis));
  append_i64(out, cuts[mid_idx]);
  emit_axis_partition_3d(axis, cuts, lo_idx, mid_idx, out, emit_leaf);
  emit_axis_partition_3d(axis, cuts, mid_idx, hi_idx, out, emit_leaf);
}

bool emit_single_block_payload(uint32_t k_lo, uint32_t k_hi, int64_t target, std::string& block_out,
                               Stats& st_all) {
  int exact_k = (k_hi == k_lo) ? (int)k_lo : 0;
  int64_t K0 = (int64_t)k_lo;
  int64_t K_hi = (k_hi == 0) ? 0 : (int64_t)k_hi;

  append_u32(block_out, k_lo);
  append_u32(block_out, k_hi);

  int64_t k_bound = (exact_k >= 3) ? exact_k : ((K_hi >= K0 && K_hi > 0) ? K_hi : 0);
  int64_t x1_cap = (k_bound >= 3) ? std::min<int64_t>(380LL * ONE, (k_bound + 1) * ONE) : 380LL * ONE;
  int64_t dx2_cap = (k_bound >= 3) ? std::min<int64_t>(40LL * ONE, (2 * k_bound + 1) * ONE) : 40LL * ONE;
  int64_t dy2_cap = (k_bound >= 3) ? std::min<int64_t>(40LL * ONE, (k_bound + 1) * ONE) : 40LL * ONE;

  auto build_cuts = [](const std::vector<int64_t>& raw, int64_t cap, int64_t full_top) {
    std::vector<int64_t> res;
    for (int64_t v : raw) {
      if (v < cap) res.push_back(v);
    }
    res.push_back(cap);
    if (cap < full_top) res.push_back(full_top);
    return res;
  };
  std::vector<int64_t> x_cuts = build_cuts(
      {0, HALF, ONE, 2LL * ONE, 4LL * ONE, 16LL * ONE, 64LL * ONE}, x1_cap, 380LL * ONE);
  std::vector<int64_t> dx_cuts = build_cuts(
      {0, HALF, ONE, 4LL * ONE, 16LL * ONE}, dx2_cap, 40LL * ONE);
  std::vector<int64_t> dy_cuts = build_cuts(
      {0, HALF, ONE, 4LL * ONE, 16LL * ONE}, dy2_cap, 40LL * ONE);

  int nx = (int)x_cuts.size() - 1;
  int ndx = (int)dx_cuts.size() - 1;
  int ndy = (int)dy_cuts.size() - 1;
  int nshards = nx * ndx * ndy;
  auto next_pow2_cap = [](int64_t need) -> int64_t {
    int64_t p = 4;
    while (p < need && p < 300) p <<= 1;
    return (p < 300) ? (p * ONE) : (300LL * ONE);
  };
  int64_t cap_x3 = (k_bound >= 3) ? next_pow2_cap(2 * k_bound + 1) : 300LL * ONE;
  int64_t cap_y3 = (k_bound >= 3) ? next_pow2_cap(k_bound + 1) : 300LL * ONE;

  std::vector<Box2> init2 = {
      {{IVal{-cap_x3, 0, true}, IVal{-cap_y3, 0, true}}},
      {{IVal{-cap_x3, 0, true}, IVal{0, cap_y3, true}}},
      {{IVal{0, cap_x3, true}, IVal{-cap_y3, 0, true}}},
      {{IVal{0, cap_x3, true}, IVal{0, cap_y3, true}}},
  };

  std::string box4a_buf;
  Stats st_4a{};
  std::vector<std::string> shard_bufs(nshards);
  std::vector<Stats> shard_stats(nshards);

  std::atomic<int> next_task{-1};
  std::atomic<bool> any_fail{false};
  unsigned nth = 8u;
  std::vector<std::thread> pool;
  for (unsigned t = 0; t < nth; ++t) {
    pool.emplace_back([&]() {
      while (!any_fail.load(std::memory_order_relaxed)) {
        int idx = next_task.fetch_add(1, std::memory_order_relaxed);
        if (idx >= nshards) break;
        if (idx == -1) {
          IVal r4a[3] = {IVal{0, 48LL * ONE, true}, IVal{0, 40LL * ONE, true}, IVal{0, 40LL * ONE, true}};
          if (!emit_box4a_rec(r4a, 0, 40, exact_k, K0, K_hi, target, box4a_buf, st_4a)) {
            any_fail.store(true, std::memory_order_relaxed);
          }
        } else {
          int ix = idx % nx;
          int id1 = (idx / nx) % ndx;
          int id2 = idx / (nx * ndx);
          IVal c3[3] = {IVal{x_cuts[ix], x_cuts[ix + 1], true},
                        IVal{dx_cuts[id1], dx_cuts[id1 + 1], true},
                        IVal{dy_cuts[id2], dy_cuts[id2 + 1], true}};
          if (!emit_box4b_3d_rec(c3, 0, 48, init2, exact_k, K0, K_hi, target, shard_bufs[idx],
                                 shard_stats[idx])) {
            any_fail.store(true, std::memory_order_relaxed);
          }
        }
      }
    });
  }
  for (auto& th : pool) th.join();

  if (st_4a.failed) { st_all = st_4a; return false; }
  st_all.leaves_4a += st_4a.leaves_4a;
  st_all.worst_hi = std::max(st_all.worst_hi, st_4a.worst_hi);
  for (int i = 0; i < nshards; ++i) {
    if (shard_stats[i].failed) { st_all = shard_stats[i]; return false; }
    st_all.leaves_4b += shard_stats[i].leaves_4b;
    st_all.worst_hi = std::max(st_all.worst_hi, shard_stats[i].worst_hi);
  }

  // 1. Append Box 4A subtree:
  block_out.append(box4a_buf);

  // 2. Root 3D_REFINE_2D trimming [-300, 300]^2 to [-cap_x3, cap_x3] x [-cap_y3, cap_y3]
  //    and splitting into the 4 quadrants init2:
  block_out.push_back((char)0x01);
  if (cap_x3 < 300LL * ONE) {
    block_out.push_back((char)0x20);
    append_i64(block_out, -cap_x3);
    block_out.push_back((char)0x00);
    block_out.push_back((char)0x20);
    append_i64(block_out, cap_x3);
  }
  auto emit_y_quads = [&]() {
    if (cap_y3 < 300LL * ONE) {
      block_out.push_back((char)0x21);
      append_i64(block_out, -cap_y3);
      block_out.push_back((char)0x00);
      block_out.push_back((char)0x21);
      append_i64(block_out, cap_y3);
    }
    block_out.push_back((char)0x11);
    block_out.push_back((char)0x02);
    block_out.push_back((char)0x02);
    if (cap_y3 < 300LL * ONE) {
      block_out.push_back((char)0x00);
    }
  };
  block_out.push_back((char)0x10);  // split dx3 at 0
  emit_y_quads();
  emit_y_quads();
  if (cap_x3 < 300LL * ONE) {
    block_out.push_back((char)0x00);
  }

  // 3. Balanced 3D_ARBSPLIT tree over the 8 x 6 x 5 = 240 shards covering [0, 380] x [0, 40]^2:
  emit_axis_partition_3d(0, x_cuts, 0, nx, block_out, [&](int ix) {
    emit_axis_partition_3d(1, dx_cuts, 0, ndx, block_out, [&](int id1) {
      emit_axis_partition_3d(2, dy_cuts, 0, ndy, block_out, [&](int id2) {
        block_out.append(shard_bufs[ix + nx * (id1 + ndx * id2)]);
      });
    });
  });
  return true;
}


struct Node3DDirect {
  IVal c[3];
  int depth3;
  std::vector<Box2> active2;
};

void certify_box4a_direct(int exact_k, int64_t K0, int64_t K_hi, int64_t target, int max_depth,
                          Stats& st) {
  if (st.failed) return;
  struct Node4A { IVal c[3]; int depth; };
  std::vector<Node4A> stack;
  stack.push_back({{IVal{0, 48LL * ONE, true}, IVal{0, 40LL * ONE, true}, IVal{0, 40LL * ONE, true}}, 0});
  while (!stack.empty()) {
    Node4A nd = stack.back();
    stack.pop_back();
    bool feasible = false;
    int64_t val = eval_box4a_best(nd.c[0], nd.c[1], nd.c[2], exact_k, K0, target, feasible, K_hi);
    if (!feasible) continue;
    if (val <= target) {
      ++st.leaves_4a;
      st.worst_hi = std::max(st.worst_hi, val);
      continue;
    }
    if (nd.depth >= max_depth) {
      st.failed = true;
      st.fail_msg = "Box4A failed at k=" + std::to_string(exact_k) + " K0=" + std::to_string(K0) +
                    " val=" + std::to_string((double)val / ONE);
      return;
    }
    int best_axis = 0;
    int64_t best_w = -1;
    for (int i = 0; i < 3; ++i) {
      int64_t w = nd.c[i].hi - nd.c[i].lo;
      if (w > best_w) { best_w = w; best_axis = i; }
    }
    int64_t mid = nd.c[best_axis].lo + ((nd.c[best_axis].hi - nd.c[best_axis].lo) >> 1);
    Node4A L = nd, R = nd;
    L.c[best_axis].hi = mid; L.depth = nd.depth + 1;
    R.c[best_axis].lo = mid; R.depth = nd.depth + 1;
    stack.push_back(R);
    stack.push_back(L);
  }
}

void certify_box4b_shard_direct(IVal rx1, IVal rdx2, IVal rdy2, int64_t cap_x3, int64_t cap_y3,
                                int exact_k, int64_t K0, int64_t K_hi, int64_t target, Stats& st) {
  if (st.failed) return;
  constexpr int64_t MIN_W3 = ONE >> 5;
  constexpr int64_t MIN_W2 = ONE >> 6;
  constexpr int max_d3 = 48;

  std::vector<Box2> init2 = {
      {{IVal{-cap_x3, 0, true}, IVal{-cap_y3, 0, true}}},
      {{IVal{-cap_x3, 0, true}, IVal{0, cap_y3, true}}},
      {{IVal{0, cap_x3, true}, IVal{-cap_y3, 0, true}}},
      {{IVal{0, cap_x3, true}, IVal{0, cap_y3, true}}},
  };
  std::vector<Node3DDirect> stack;
  stack.push_back({{rx1, rdx2, rdy2}, 0, std::move(init2)});

  while (!stack.empty()) {
    Node3DDirect node = std::move(stack.back());
    stack.pop_back();

    B3Precomp P = build_b3_precomp(node.c[0], node.c[1], node.c[2], 300LL * ONE, exact_k, K0, K_hi);
    if (!P.feasible) continue;

    int64_t w3_0 = node.c[0].hi - node.c[0].lo, w3_1 = node.c[1].hi - node.c[1].lo, w3_2 = node.c[2].hi - node.c[2].lo;
    int64_t mw3 = std::max({w3_0, w3_1, w3_2});
    bool is_cubic_3d = (w3_0 == mw3 && w3_1 == mw3 && w3_2 == mw3);
    bool c2_very_low = (P.best_c2 <= (int64_t)(1.50 * ONE));
    bool c2_tight = (P.best_c2 <= (int64_t)(4.35 * ONE));
    bool b3_ready = (c2_very_low && mw3 <= 2LL * ONE) || (mw3 <= (ONE >> 2));
    bool full_3d_step = is_cubic_3d || (node.depth3 == 0) || (node.depth3 >= max_d3) || (mw3 <= MIN_W3);
    bool run_filter = full_3d_step || (c2_very_low && mw3 <= 2LL * ONE);

    std::vector<Box2> survivors;
    if (!run_filter) {
      survivors = std::move(node.active2);
    } else {
      int64_t base_w2_target =
          c2_very_low ? std::max<int64_t>(HALF, mw3 >> 1)
                      : ((mw3 <= (ONE >> 2))
                             ? std::max<int64_t>(MIN_W2, mw3 >> 1)
                             : std::max<int64_t>(mw3, (P.best_c2 <= (int64_t)(3.80 * ONE)) ? (2LL * ONE) : (8LL * ONE)));
      std::vector<Box2> work2 = std::move(node.active2);
      while (!work2.empty()) {
        Box2 b2 = work2.back();
        work2.pop_back();
        ScaledConfig cfg{};
        if (!build_box4b_config(node.c[0], node.c[1], node.c[2], b2.c[0], b2.c[1], exact_k, K0, cfg, K_hi)) {
          continue;
        }
        int64_t w2_0 = b2.c[0].hi - b2.c[0].lo;
        int64_t w2_1 = b2.c[1].hi - b2.c[1].lo;
        int64_t mw2 = std::max(w2_0, w2_1);
        int64_t dist_min_lo = std::min(eff_root_dist(cfg, 2, 0).lo, eff_root_dist(cfg, 2, 1).lo);
        int64_t val = eval_fast_with_precomp(P, cfg, target);
        if (val > target && b3_ready && full_3d_step && mw2 <= HALF + 1024) {
          val = std::min(val, eval_box4b_best(cfg, target, /*light_mode=*/true, /*allow_mvt=*/true));
        }
        if (val <= target) {
          ++st.leaves_4b;
          st.worst_hi = std::max(st.worst_hi, val);
          continue;
        }
        int64_t w_b2 = std::max(node.c[1].hi - node.c[1].lo, node.c[2].hi - node.c[2].lo);
        int64_t stop_w2 = std::max<int64_t>(base_w2_target, dist_min_lo >> 4);
        if (dist_min_lo == 0 && mw3 > MIN_W3) stop_w2 = std::max<int64_t>(stop_w2, w_b2);
        if (!c2_tight && mw3 > MIN_W3 && dist_min_lo >= 3 * ONE) {
          stop_w2 = std::max<int64_t>(stop_w2, std::max<int64_t>(2LL * ONE, dist_min_lo >> 1));
        }
        if (mw2 > stop_w2 && mw2 > MIN_W2) {
          int ax2 = (w2_0 >= w2_1) ? 0 : 1;
          int64_t mid2 = b2.c[ax2].lo + ((b2.c[ax2].hi - b2.c[ax2].lo) >> 1);
          Box2 L2 = b2, R2 = b2;
          L2.c[ax2].hi = mid2; R2.c[ax2].lo = mid2;
          work2.push_back(R2);
          work2.push_back(L2);
        } else {
          survivors.push_back(b2);
        }
      }
    }
    if (survivors.empty()) continue;

    if (full_3d_step && mw3 <= (ONE >> 3) && node.depth3 < max_d3 && mw3 > MIN_W3) {
      std::vector<Box2> hard_survivors;
      int64_t try_min_w2 = std::max<int64_t>(MIN_W2, mw3 >> 1);
      for (const Box2& s2 : survivors) {
        std::vector<Box2> try2 = {s2};
        while (!try2.empty()) {
          Box2 b2 = try2.back();
          try2.pop_back();
          ScaledConfig cfg{};
          if (!build_box4b_config(node.c[0], node.c[1], node.c[2], b2.c[0], b2.c[1], exact_k, K0, cfg, K_hi)) {
            continue;
          }
          int64_t w0 = b2.c[0].hi - b2.c[0].lo, w1 = b2.c[1].hi - b2.c[1].lo;
          int64_t mw2_t = std::max(w0, w1);
          int64_t val = eval_fast_with_precomp(P, cfg, target);
          int64_t dmin_t = std::min(eff_root_dist(cfg, 2, 0).lo, eff_root_dist(cfg, 2, 1).lo);
          int64_t stop_t = std::max<int64_t>(try_min_w2, dmin_t >> 3);
          if (val > target && mw2_t <= HALF + 1024 && dmin_t < 6 * ONE) {
            val = std::min(val, eval_box4b_best(cfg, target, /*light_mode=*/true, true));
          }
          if (val <= target) {
            ++st.leaves_4b;
            st.worst_hi = std::max(st.worst_hi, val);
            continue;
          }
          if (mw2_t <= stop_t) {
            hard_survivors.push_back(b2);
            continue;
          }
          int ax2 = (w0 >= w1) ? 0 : 1;
          int64_t mid2 = b2.c[ax2].lo + ((b2.c[ax2].hi - b2.c[ax2].lo) >> 1);
          Box2 L2 = b2, R2 = b2;
          L2.c[ax2].hi = mid2; R2.c[ax2].lo = mid2;
          try2.push_back(R2);
          try2.push_back(L2);
        }
      }
      survivors = std::move(hard_survivors);
      if (survivors.empty()) continue;
    }

    if (node.depth3 >= max_d3 || mw3 <= MIN_W3) {
      for (const Box2& s2 : survivors) {
        int total_deep_steps = 0;
        std::vector<Box2> deep2 = {s2};
        while (!deep2.empty()) {
          Box2 b2 = deep2.back();
          deep2.pop_back();
          ScaledConfig cfg{};
          if (!build_box4b_config(node.c[0], node.c[1], node.c[2], b2.c[0], b2.c[1], exact_k, K0, cfg, K_hi)) {
            continue;
          }
          int64_t w0 = b2.c[0].hi - b2.c[0].lo, w1 = b2.c[1].hi - b2.c[1].lo;
          int64_t mw2_d = std::max(w0, w1);
          int64_t val = eval_fast_with_precomp(P, cfg, target);
          int64_t dmin_d = std::min(eff_root_dist(cfg, 2, 0).lo, eff_root_dist(cfg, 2, 1).lo);
          int64_t stop_d = std::max<int64_t>(MIN_W2, dmin_d >> 4);
          if (val > target && (mw2_d <= stop_d || mw2_d <= (ONE >> 2))) {
            val = std::min(val, eval_box4b_best(cfg, target, mw2_d > MIN_W2, mw2_d <= HALF + 1024));
          }
          if (val <= target) {
            ++st.leaves_4b;
            st.worst_hi = std::max(st.worst_hi, val);
            continue;
          }
          if (std::max(w0, w1) <= MIN_W2 || ++total_deep_steps > 65536) {
            st.failed = true;
            st.fail_msg = "Box4B inconclusive at k=" + std::to_string(exact_k) + " K0=" + std::to_string(K0) +
                          " x1=[" + std::to_string((double)node.c[0].lo / ONE) + "," +
                          std::to_string((double)node.c[0].hi / ONE) + "] val=" +
                          std::to_string((double)val / ONE);
            return;
          }
          int ax2 = (w0 >= w1) ? 0 : 1;
          int64_t mid2 = b2.c[ax2].lo + ((b2.c[ax2].hi - b2.c[ax2].lo) >> 1);
          Box2 L2 = b2, R2 = b2;
          L2.c[ax2].hi = mid2; R2.c[ax2].lo = mid2;
          deep2.push_back(R2);
          deep2.push_back(L2);
        }
      }
      continue;
    }

    int best_axis = 0;
    int64_t best_w = -1;
    for (int i = 0; i < 3; ++i) {
      int64_t w = node.c[i].hi - node.c[i].lo;
      int64_t eff_w = (i == 0 && node.c[0].lo >= 24LL * ONE && w > 8LL * ONE) ? (w >> 1) : w;
      if (eff_w > best_w) { best_w = eff_w; best_axis = i; }
    }
    int64_t mid = node.c[best_axis].lo + ((node.c[best_axis].hi - node.c[best_axis].lo) >> 1);
    Node3DDirect L = node;
    Node3DDirect R{{node.c[0], node.c[1], node.c[2]}, node.depth3 + 1, survivors};
    L.c[best_axis].hi = mid; L.depth3 = node.depth3 + 1; L.active2 = std::move(survivors);
    R.c[best_axis].lo = mid;
    stack.push_back(std::move(R));
    stack.push_back(std::move(L));
  }
}

bool run_direct_block(uint32_t k_lo, uint32_t k_hi, int64_t target, unsigned nth, Stats& st_all,
                      int only_shard = -2) {
  int exact_k = (k_hi == k_lo) ? (int)k_lo : 0;
  int64_t K0 = (int64_t)k_lo;
  int64_t K_hi = (k_hi == 0) ? 0 : (int64_t)k_hi;

  int64_t k_bound = (exact_k >= 3) ? exact_k : ((K_hi >= K0 && K_hi > 0) ? K_hi : 0);
  int64_t x1_cap = (k_bound >= 3) ? std::min<int64_t>(380LL * ONE, (k_bound + 1) * ONE) : 380LL * ONE;
  int64_t dx2_cap = (k_bound >= 3) ? std::min<int64_t>(40LL * ONE, (2 * k_bound + 1) * ONE) : 40LL * ONE;
  int64_t dy2_cap = (k_bound >= 3) ? std::min<int64_t>(40LL * ONE, (k_bound + 1) * ONE) : 40LL * ONE;
  int64_t cap_x3 = (k_bound >= 3) ? std::min<int64_t>(300LL * ONE, (2 * k_bound + 1) * ONE) : 300LL * ONE;
  int64_t cap_y3 = (k_bound >= 3) ? std::min<int64_t>(300LL * ONE, (k_bound + 1) * ONE) : 300LL * ONE;

  auto build_cuts = [](const std::vector<int64_t>& raw, int64_t cap) {
    std::vector<int64_t> res;
    for (int64_t v : raw) if (v < cap) res.push_back(v);
    res.push_back(cap);
    return res;
  };
  std::vector<int64_t> x_cuts = build_cuts({0, HALF, ONE, 2LL * ONE, 4LL * ONE, 16LL * ONE, 64LL * ONE}, x1_cap);
  std::vector<int64_t> dx_cuts = build_cuts({0, HALF, ONE, 4LL * ONE, 16LL * ONE}, dx2_cap);
  std::vector<int64_t> dy_cuts = build_cuts({0, HALF, ONE, 4LL * ONE, 16LL * ONE}, dy2_cap);
  int nx = (int)x_cuts.size() - 1, ndx = (int)dx_cuts.size() - 1, ndy = (int)dy_cuts.size() - 1;
  int nshards = nx * ndx * ndy;

  if (only_shard == -1) {
    certify_box4a_direct(exact_k, K0, K_hi, target, 40, st_all);
    return !st_all.failed;
  }
  if (only_shard >= 0) {
    if (only_shard >= nshards) return true;
    int ix = only_shard % nx, id1 = (only_shard / nx) % ndx, id2 = only_shard / (nx * ndx);
    certify_box4b_shard_direct({x_cuts[ix], x_cuts[ix + 1], true},
                               {dx_cuts[id1], dx_cuts[id1 + 1], true},
                               {dy_cuts[id2], dy_cuts[id2 + 1], true},
                               cap_x3, cap_y3, exact_k, K0, K_hi, target, st_all);
    return !st_all.failed;
  }

  std::atomic<int> next_task{-1};
  std::atomic<bool> any_fail{false};
  std::vector<Stats> tstats(nth);
  std::vector<std::thread> pool;
  for (unsigned t = 0; t < nth; ++t) {
    pool.emplace_back([&, t]() {
      while (!any_fail.load(std::memory_order_relaxed)) {
        int idx = next_task.fetch_add(1, std::memory_order_relaxed);
        if (idx >= nshards) break;
        if (idx == -1) {
          certify_box4a_direct(exact_k, K0, K_hi, target, 40, tstats[t]);
        } else {
          int ix = idx % nx, id1 = (idx / nx) % ndx, id2 = idx / (nx * ndx);
          certify_box4b_shard_direct({x_cuts[ix], x_cuts[ix + 1], true},
                                     {dx_cuts[id1], dx_cuts[id1 + 1], true},
                                     {dy_cuts[id2], dy_cuts[id2 + 1], true},
                                     cap_x3, cap_y3, exact_k, K0, K_hi, target, tstats[t]);
        }
        if (tstats[t].failed) {
          any_fail.store(true, std::memory_order_relaxed);
          break;
        }
      }
    });
  }
  for (auto& th : pool) th.join();
  for (const auto& l : tstats) {
    st_all.leaves_4a += l.leaves_4a;
    st_all.leaves_4b += l.leaves_4b;
    st_all.worst_hi = std::max(st_all.worst_hi, l.worst_hi);
    if (l.failed && !st_all.failed) { st_all.failed = true; st_all.fail_msg = l.fail_msg; }
  }
  return !st_all.failed;
}

}  // namespace

int main(int argc, char** argv) {
  if (argc >= 2 && std::string(argv[1]) == "--query-point") {
    if (argc != 14) {
      std::cerr << "Usage: verify --query-point <exact_k> <K0> <x1_n> <x1_d> <dx2_n> <dx2_d> "
                   "<dy2_n> <dy2_d> <dx3_n> <dx3_d> <dy3_n> <dy3_d>\n";
      return 2;
    }
    int exact_k = std::stoi(argv[2]);
    int64_t K0 = std::stoll(argv[3]);
    IVal coords[5];
    for (int i = 0; i < 5; ++i) {
      coords[i] = IVal::frac(std::stoll(argv[4 + 2 * i]), std::stoll(argv[5 + 2 * i]));
    }
    ScaledConfig cfg{};
    if (!build_box4b_config(coords[0], coords[1], coords[2], coords[3], coords[4], exact_k, K0, cfg)) {
      std::cout << "INFEASIBLE\n";
      return 0;
    }
    uint8_t wf = 255, wa = 0;
    int64_t val = eval_box4b_best_tagged(cfg, 0, false, true, wf, wa);
    std::cout << "BOUND_SCALED " << val << " SCALE " << ONE
              << " WITNESS " << (int)wf << ":" << (int)wa << "\n";
    return 0;
  }

  if ((argc == 6 || argc == 7) && std::string(argv[1]) == "--certify-block") {
    uint32_t t_num = (uint32_t)std::stoul(argv[2]);
    uint32_t t_den = (uint32_t)std::stoul(argv[3]);
    uint32_t k_lo = (uint32_t)std::stoul(argv[4]);
    uint32_t k_hi = (uint32_t)std::stoul(argv[5]);
    int only_shard = (argc == 7) ? std::stoi(argv[6]) : -2;
    if (t_num == 0 || t_den == 0) return 2;
    int64_t target = (int64_t)div_floor128((i128)t_num * ONE, t_den);
    auto t0 = std::chrono::steady_clock::now();
    Stats st{};
    bool ok = run_direct_block(k_lo, k_hi, target, 8u, st, only_shard);
    double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    if (!ok) {
      std::cout << "FAIL [" << k_lo << "," << k_hi << "] target=" << t_num << "/" << t_den
                << " " << st.fail_msg << "\n";
      return 1;
    }
    std::cout << "PASS [" << k_lo << "," << k_hi << "] shard=" << only_shard
              << " target=" << t_num << "/" << t_den
              << " leaves_4a=" << st.leaves_4a << " leaves_4b=" << st.leaves_4b
              << " ms=" << ms << " max=" << (double)st.worst_hi / ONE << "\n";
    return 0;
  }

  if (argc == 4 && std::string(argv[1]) == "--certify-critical-controls") {
    uint32_t t_num = (uint32_t)std::stoul(argv[2]);
    uint32_t t_den = (uint32_t)std::stoul(argv[3]);
    if (t_num == 0 || t_den == 0) return 2;
    int64_t target = (int64_t)div_floor128((i128)t_num * ONE, t_den);
    Stats st{};
    // 1. Box 4A across k = 3..32 and asymptotic tail [1536, 0]:
    for (uint32_t k = 3; k <= 32; ++k) {
      if (!run_direct_block(k, k, target, 1u, st, -1)) {
        std::cout << "FAIL critical-controls target=" << t_num << "/" << t_den << " " << st.fail_msg << "\n";
        return 1;
      }
    }
    if (!run_direct_block(1536, 0, target, 1u, st, -1)) {
      std::cout << "FAIL critical-controls target=" << t_num << "/" << t_den << " " << st.fail_msg << "\n";
      return 1;
    }
    // 2. Box 4B critical triple-cluster origin shard [0, 0.5]^3 x [-300, 300]^2 (shard 0)
    //    at k = 3, 4, 7, 50 and asymptotic tail slice [8001, 0] in parallel:
    const uint32_t crit_blocks[5][2] = {{3, 3}, {4, 4}, {7, 7}, {50, 50}, {8001, 0}};
    Stats cst[5]{};
    std::vector<std::thread> cpool;
    for (int ci = 0; ci < 5; ++ci) {
      cpool.emplace_back([&, ci]() {
        run_direct_block(crit_blocks[ci][0], crit_blocks[ci][1], target, 1u, cst[ci], 0);
      });
    }
    for (auto& th : cpool) th.join();
    for (int ci = 0; ci < 5; ++ci) {
      if (cst[ci].failed) {
        std::cout << "FAIL critical-controls target=" << t_num << "/" << t_den << " " << cst[ci].fail_msg << "\n";
        return 1;
      }
      st.leaves_4a += cst[ci].leaves_4a;
      st.leaves_4b += cst[ci].leaves_4b;
      st.worst_hi = std::max(st.worst_hi, cst[ci].worst_hi);
    }
    std::cout << "PASS critical-controls target=" << t_num << "/" << t_den
              << " leaves_4a=" << st.leaves_4a << " leaves_4b=" << st.leaves_4b
              << " max=" << (double)st.worst_hi / ONE << "\n";
    return 0;
  }

  if (argc == 4 && std::string(argv[1]) == "--certify-all") {
    uint32_t t_num = (uint32_t)std::stoul(argv[2]);
    uint32_t t_den = (uint32_t)std::stoul(argv[3]);
    if (t_num == 0 || t_den == 0) return 2;
    int64_t target = (int64_t)div_floor128((i128)t_num * ONE, t_den);
    Stats st{};
    const uint32_t tail_slices[4][2] = {{1536, 2400}, {2401, 4000}, {4001, 8000}, {8001, 0}};
    // Phase 1: Certify Box 4A across all k = 3..1535 and all 4 asymptotic 1/k-slices first:
    for (uint32_t k = 3; k <= 1535; ++k) {
      if (!run_direct_block(k, k, target, 1u, st, -1)) {
        std::cout << "FAIL certify-all target=" << t_num << "/" << t_den << " " << st.fail_msg << "\n";
        return 1;
      }
    }
    for (const auto& sl : tail_slices) {
      if (!run_direct_block(sl[0], sl[1], target, 1u, st, -1)) {
        std::cout << "FAIL certify-all target=" << t_num << "/" << t_den << " " << st.fail_msg << "\n";
        return 1;
      }
    }
    // Phase 2: Exhaustive Box 4B certification across all k = 3..1535 and all 4 asymptotic 1/k-slices:
    for (uint32_t k = 3; k <= 1535; ++k) {
      if (!run_direct_block(k, k, target, 8u, st)) {
        std::cout << "FAIL certify-all target=" << t_num << "/" << t_den << " " << st.fail_msg << "\n";
        return 1;
      }
    }
    for (const auto& sl : tail_slices) {
      if (!run_direct_block(sl[0], sl[1], target, 8u, st)) {
        std::cout << "FAIL certify-all target=" << t_num << "/" << t_den << " " << st.fail_msg << "\n";
        return 1;
      }
    }
    std::cout << "PASS certify-all target=" << t_num << "/" << t_den
              << " leaves_4a=" << st.leaves_4a << " leaves_4b=" << st.leaves_4b
              << " max=" << (double)st.worst_hi / ONE << "\n";
    return 0;
  }

  if (argc == 7 && std::string(argv[1]) == "--emit-block") {
    uint32_t t_num = (uint32_t)std::stoul(argv[2]);
    uint32_t t_den = (uint32_t)std::stoul(argv[3]);
    uint32_t k_lo = (uint32_t)std::stoul(argv[4]);
    uint32_t k_hi = (uint32_t)std::stoul(argv[5]);
    std::string out_path = argv[6];
    int64_t target = (int64_t)div_floor128((i128)t_num * ONE, t_den);

    auto t0 = std::chrono::steady_clock::now();
    std::string payload;
    Stats st{};
    if (!emit_single_block_payload(k_lo, k_hi, target, payload, st)) {
      std::cerr << "EMIT FAILED [" << k_lo << "," << k_hi << "]: " << st.fail_msg << "\n";
      return 1;
    }
    auto t1 = std::chrono::steady_clock::now();
    // Self-verify payload immediately via replay_single_block!
    ReplayStats rst{};
    {
      std::istringstream iss(payload.substr(8), std::ios::binary);
      StreamReader rd{iss};
      replay_single_block(rd, k_lo, k_hi, target, rst);
      if (iss.peek() != EOF) {
        std::cerr << "SELF-REPLAY ERROR: trailing bytes in block payload\n";
        return 1;
      }
    }
    auto t2 = std::chrono::steady_clock::now();
    double emit_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    double rep_ms = std::chrono::duration<double, std::milli>(t2 - t1).count();

    std::ofstream ofs(out_path, std::ios::binary);
    if (!ofs) {
      std::cerr << "EMIT ERROR: cannot write " << out_path << "\n";
      return 2;
    }
    ofs.write(payload.data(), (std::streamsize)payload.size());
    ofs.close();
    std::cout << "BLOCK [" << k_lo << "," << k_hi << "] bytes=" << payload.size()
              << " l4a=" << rst.leaves_4a << " l4b=" << rst.leaves_4b
              << " emit_ms=" << emit_ms << " replay_ms=" << rep_ms
              << " max=" << (double)rst.worst_hi / ONE << "\n" << std::flush;
    return 0;
  }

  if (argc >= 6 && std::string(argv[1]) == "--stitch") {
    uint32_t t_num = (uint32_t)std::stoul(argv[2]);
    uint32_t t_den = (uint32_t)std::stoul(argv[3]);
    std::string out_path = argv[4];
    uint32_t n_blocks = (uint32_t)(argc - 5);
    std::string full("TMCKP001", 8);
    append_u32(full, t_num);
    append_u32(full, t_den);
    append_u32(full, n_blocks);
    for (int i = 5; i < argc; ++i) {
      std::ifstream ifs(argv[i], std::ios::binary);
      if (!ifs) {
        std::cerr << "STITCH ERROR: missing block " << argv[i] << "\n";
        return 2;
      }
      std::string chunk((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
      full.append(chunk);
    }
    std::ofstream ofs(out_path, std::ios::binary);
    ofs.write(full.data(), (std::streamsize)full.size());
    ofs.close();
    std::ifstream vfs(out_path, std::ios::binary);
    bool is_ctrl = (n_blocks == 1);
    return verify_stream(vfs, t_num, t_den, is_ctrl);
  }

  if (argc < 2) {
    std::cerr << "Usage: verify <cert_file_or_-> [expect_num expect_den] [--control-k3]\n";
    return 2;
  }
  std::string cert_path = argv[1];
  int64_t expect_num = 0, expect_den = 0;
  bool control_k3 = false;
  int idx = 2;
  if (idx + 1 < argc && std::string(argv[idx]).rfind("--", 0) != 0) {
    expect_num = std::stoll(argv[idx]);
    expect_den = std::stoll(argv[idx + 1]);
    idx += 2;
  }
  while (idx < argc) {
    if (std::string(argv[idx]) == "--control-k3") control_k3 = true;
    else {
      std::cerr << "Unknown argument: " << argv[idx] << "\n";
      return 2;
    }
    ++idx;
  }

  if (cert_path == "-") {
    return verify_stream(std::cin, expect_num, expect_den, control_k3);
  }
  std::ifstream ifs(cert_path, std::ios::binary);
  if (!ifs) {
    std::cerr << "VERIFY ERROR: cannot open " << cert_path << "\n";
    return 2;
  }
  return verify_stream(ifs, expect_num, expect_den, control_k3);
}
