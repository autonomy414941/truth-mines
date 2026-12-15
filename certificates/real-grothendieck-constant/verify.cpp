// Independent C++20 fixed-point polynomial contraction verifier for
// `TruthMines.RealGrothendieckConstant.HeadContractionSoundness`
// (`miniBandIntSeq nLo count` and `HeadContractionSurplusCertified`).
//
// Evaluates the exact 2^108-scaled integer sequence `miniBandIntSeq(nLo, count)`
// defined in `HeadContractionIntSeq.lean` using exact 2-prime 62-bit
// 4096-point lazy Harvey DIF/DIT Montgomery Number-Theoretic Transforms
// (modulus M = P0 * P1 > 2^123.99 >> 2 * 2^110, with runtime 2^118 margin assertions),
// cache-blocked 32-row inner-pair tiling, 256-bit final contraction accumulators,
// and optional textbook O(K^2) 256-bit cross-checks (`--naive-spot-check`).

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#if defined(__GNUC__) && !defined(__clang__) && defined(__x86_64__)
#define TM_HOT_TARGET __attribute__((target_clones("default", "avx2,bmi2")))
#else
#define TM_HOT_TARGET
#endif

namespace {

constexpr int N_INNER = 633;
constexpr int N_DEG = 1472;
constexpr int N_RANK = 104;
constexpr int N_PENG = 41;
constexpr int NTT_LEN = 4096;
constexpr uint64_t MAGIC_HEADER = 0x5247435f48433132ULL;

// Two 62-bit NTT primes P_i = c_i * 4096 + 1 with 4 * P_i < 2^64 and
// P0 * P1 = 21267647932557898397047025864548384769 (> 2 * 10^37 > 2^123.99).
// Unconditional Cauchy-Schwarz bound across all pairs: max convolution magnitude < 2^110.
constexpr uint64_t P0 = 4611686018427322369ULL; // 2^62 - 65535, g = 7
constexpr uint64_t P1 = 4611686018427289601ULL; // 2^62 - 98303, g = 3
constexpr uint64_t G0 = 7ULL;
constexpr uint64_t G1 = 3ULL;
constexpr uint64_t INV_P0_MOD_P1 = 4611545280938934276ULL;

using i128 = __int128;
using u128 = unsigned __int128;

struct U256 {
    uint64_t w[4];
};

inline U256 u256_zero() { return U256{{0, 0, 0, 0}}; }

inline U256 u256_from_i128(i128 x) {
    u128 ux = static_cast<u128>(x);
    uint64_t fill = (x < 0) ? ~0ULL : 0ULL;
    return U256{{static_cast<uint64_t>(ux), static_cast<uint64_t>(ux >> 64), fill, fill}};
}

inline U256 u256_add(const U256& a, const U256& b) {
    U256 r{};
    u128 c = 0;
    for (int i = 0; i < 4; ++i) {
        u128 s = static_cast<u128>(a.w[i]) + b.w[i] + c;
        r.w[i] = static_cast<uint64_t>(s);
        c = s >> 64;
    }
    return r;
}

inline U256 u256_sub(const U256& a, const U256& b) {
    U256 r{};
    u128 borrow = 0;
    for (int i = 0; i < 4; ++i) {
        u128 ai = a.w[i];
        u128 bi = static_cast<u128>(b.w[i]) + borrow;
        r.w[i] = static_cast<uint64_t>(ai - bi);
        borrow = (ai < bi) ? 1 : 0;
    }
    return r;
}

inline U256 u256_neg(const U256& a) {
    return u256_sub(u256_zero(), a);
}

inline bool u256_is_neg(const U256& a) {
    return (a.w[3] >> 63) != 0;
}

inline U256 u256_mul_u64_unsigned(const U256& a, uint64_t m) {
    U256 r{};
    u128 c = 0;
    for (int i = 0; i < 4; ++i) {
        u128 p = static_cast<u128>(a.w[i]) * m + c;
        r.w[i] = static_cast<uint64_t>(p);
        c = p >> 64;
    }
    return r;
}

inline U256 u256_mul_small_signed(const U256& a, int64_t m) {
    if (m == 0) return u256_zero();
    bool neg = u256_is_neg(a);
    U256 mag = neg ? u256_neg(a) : a;
    bool mneg = (m < 0);
    uint64_t mm = mneg ? static_cast<uint64_t>(-(static_cast<i128>(m))) : static_cast<uint64_t>(m);
    U256 prod = u256_mul_u64_unsigned(mag, mm);
    return (neg ^ mneg) ? u256_neg(prod) : prod;
}

inline i128 u256_ashr_to_i128(const U256& a, int sh) {
    uint64_t w0 = (a.w[0] >> sh) | (a.w[1] << (64 - sh));
    uint64_t w1 = (a.w[1] >> sh) | (a.w[2] << (64 - sh));
    uint64_t w2 = (a.w[2] >> sh) | (a.w[3] << (64 - sh));
    uint64_t sign_ext = (u256_is_neg(a)) ? ~0ULL : 0ULL;
    if (w2 != sign_ext || ((w1 >> 63) != (sign_ext & 1ULL))) {
        throw std::overflow_error("u256_ashr_to_i128 overflowed signed 128-bit range");
    }
    u128 raw = (static_cast<u128>(w1) << 64) | static_cast<u128>(w0);
    return static_cast<i128>(raw);
}

inline i128 u256_to_i128_checked(const U256& a) {
    uint64_t sign_ext = u256_is_neg(a) ? ~0ULL : 0ULL;
    if (a.w[2] != sign_ext || a.w[3] != sign_ext || ((a.w[1] >> 63) != (sign_ext & 1ULL))) {
        throw std::overflow_error("u256_to_i128_checked overflowed signed 128-bit range");
    }
    u128 raw = (static_cast<u128>(a.w[1]) << 64) | static_cast<u128>(a.w[0]);
    return static_cast<i128>(raw);
}

std::string i128_to_string(i128 v) {
    if (v == 0) return "0";
    bool neg = (v < 0);
    u128 u = neg ? (static_cast<u128>(0) - static_cast<u128>(v)) : static_cast<u128>(v);
    std::string s;
    while (u > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(u % 10)));
        u /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

inline uint64_t mod_add(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return (s >= p) ? (s - p) : s;
}

inline uint64_t mod_sub(uint64_t a, uint64_t b, uint64_t p) {
    return (a >= b) ? (a - b) : (a + p - b);
}

inline uint64_t mod_mul_slow(uint64_t a, uint64_t b, uint64_t p) {
    return static_cast<uint64_t>((static_cast<u128>(a) * b) % p);
}

uint64_t mod_pow_slow(uint64_t base, uint64_t exp, uint64_t p) {
    uint64_t res = 1;
    base %= p;
    while (exp > 0) {
        if (exp & 1ULL) res = mod_mul_slow(res, base, p);
        base = mod_mul_slow(base, base, p);
        exp >>= 1;
    }
    return res;
}

uint64_t compute_neg_inv64(uint64_t p) {
    uint64_t inv = 1;
    for (int i = 0; i < 6; ++i) {
        inv *= 2ULL - p * inv;
    }
    uint64_t neg_inv = 0ULL - inv;
    if (static_cast<uint64_t>(p * neg_inv) != ~0ULL) {
        throw std::logic_error("Montgomery neg_inv64 verification failed");
    }
    return neg_inv;
}

inline uint64_t mont_encode_slow(uint64_t x, uint64_t p) {
    return static_cast<uint64_t>((static_cast<u128>(x % p) << 64) % p);
}

// Lazy 64-bit Harvey-Montgomery reduction for p < 2^62:
// Whenever a * b < 2^64 * p (in particular a < 4p, b < p OR a < 2p, b < 2p),
// returns `(a * b * 2^{-64}) mod p` in `[0, 2p)` with zero branches.
inline uint64_t mont_mul_lazy(uint64_t a, uint64_t b, uint64_t p, uint64_t neg_inv) {
    u128 t = static_cast<u128>(a) * b;
    uint64_t q = static_cast<uint64_t>(t) * neg_inv;
    return static_cast<uint64_t>((t + static_cast<u128>(q) * p) >> 64);
}

inline uint64_t mont_mul_strict(uint64_t a, uint64_t b, uint64_t p, uint64_t neg_inv) {
    uint64_t m = mont_mul_lazy(a, b, p, neg_inv);
    return (m >= p) ? (m - p) : m;
}

struct NttPlan {
    uint64_t p{};
    uint64_t neg_inv{};
    uint64_t n_inv_r2{};   // (NTT_LEN^{-1} * 2^{128}) mod p, canceling 2^{-64} from pointwise mont_mul_lazy
    uint64_t sh60_mont{};  // (2^{60} * 2^{64}) mod p
    alignas(64) std::array<uint64_t, NTT_LEN> fwd_roots_mont{};
    alignas(64) std::array<uint64_t, NTT_LEN> inv_roots_mont{};

    void init(uint64_t prime, uint64_t g) {
        if (prime >= (1ULL << 62) || (prime - 1ULL) % NTT_LEN != 0ULL) {
            throw std::logic_error("NTT prime violates 62-bit Harvey constraint");
        }
        if (mod_pow_slow(g, (prime - 1ULL) / 2ULL, prime) != prime - 1ULL) {
            throw std::logic_error("Invalid primitive root for NTT prime");
        }
        p = prime;
        neg_inv = compute_neg_inv64(p);
        uint64_t n_inv = mod_pow_slow(NTT_LEN, p - 2, p);
        n_inv_r2 = mont_encode_slow(mont_encode_slow(n_inv, p), p);
        sh60_mont = mont_encode_slow(1ULL << 60, p);
        for (int len = 2; len <= NTT_LEN; len <<= 1) {
            int half = len >> 1;
            uint64_t wf = mod_pow_slow(g, (p - 1) / static_cast<uint64_t>(len), p);
            uint64_t wi = mod_pow_slow(wf, p - 2, p);
            uint64_t cf = 1, ci = 1;
            for (int j = 0; j < half; ++j) {
                fwd_roots_mont[half + j] = mont_encode_slow(cf, p);
                inv_roots_mont[half + j] = mont_encode_slow(ci, p);
                cf = mod_mul_slow(cf, wf, p);
                ci = mod_mul_slow(ci, wi, p);
            }
        }
    }

    // Division-free conversion of signed `int64_t v` (`|v| < 2^61 < P_i`) to `[0, p)`.
    inline uint64_t i64_to_mod(int64_t v) const {
        if (v >= 0) {
            uint64_t uv = static_cast<uint64_t>(v);
            return (uv >= p) ? (uv - p) : uv;
        } else {
            uint64_t mag = static_cast<uint64_t>(-(static_cast<i128>(v)));
            uint64_t r = (mag >= p) ? (mag - p) : mag;
            return (r == 0) ? 0ULL : (p - r);
        }
    }

    inline uint64_t i128_to_mod_fast(i128 v) const {
        if (v >= -(static_cast<i128>(p)) && v < static_cast<i128>(p)) {
            return (v >= 0) ? static_cast<uint64_t>(v)
                            : ((v == 0) ? 0ULL : (p - static_cast<uint64_t>(-v)));
        }
        bool neg = (v < 0);
        u128 uv = neg ? (static_cast<u128>(0) - static_cast<u128>(v)) : static_cast<u128>(v);
        uint64_t lo = static_cast<uint64_t>(uv) & ((1ULL << 60) - 1ULL);
        u128 hi128 = uv >> 60;
        uint64_t mag_mod;
        if (hi128 >= p) {
            mag_mod = static_cast<uint64_t>(uv % p);
        } else {
            uint64_t hi_mod = mont_mul_strict(static_cast<uint64_t>(hi128), sh60_mont, p, neg_inv);
            mag_mod = mod_add(hi_mod, lo, p);
        }
        return (!neg || mag_mod == 0) ? mag_mod : (p - mag_mod);
    }
};

TM_HOT_TARGET
void ntt_dif(const NttPlan& pl, uint64_t* __restrict__ a) {
    const uint64_t lp = pl.p;
    const uint64_t lp2 = lp << 1;
    const uint64_t lni = pl.neg_inv;
    for (int len = NTT_LEN; len >= 2; len >>= 1) {
        const int half = len >> 1;
        const uint64_t* __restrict__ wtab = &pl.fwd_roots_mont[half];
        for (int i = 0; i < NTT_LEN; i += len) {
            for (int j = 0; j < half; ++j) {
                uint64_t u = a[i + j];
                if (u >= lp2) u -= lp2;
                uint64_t v = a[i + j + half];
                if (v >= lp2) v -= lp2;
                a[i + j] = u + v;
                a[i + j + half] = mont_mul_lazy(u + lp2 - v, wtab[j], lp, lni);
            }
        }
    }
    for (int i = 0; i < NTT_LEN; ++i) {
        if (a[i] >= lp2) a[i] -= lp2;
    }
}

TM_HOT_TARGET
void ntt_dit(const NttPlan& pl, uint64_t* __restrict__ a) {
    const uint64_t lp = pl.p;
    const uint64_t lp2 = lp << 1;
    const uint64_t lni = pl.neg_inv;
    for (int len = 2; len <= NTT_LEN; len <<= 1) {
        const int half = len >> 1;
        const uint64_t* __restrict__ wtab = &pl.inv_roots_mont[half];
        for (int i = 0; i < NTT_LEN; i += len) {
            for (int j = 0; j < half; ++j) {
                uint64_t u = a[i + j];
                if (u >= lp2) u -= lp2;
                uint64_t t = mont_mul_lazy(a[i + j + half], wtab[j], lp, lni);
                a[i + j] = u + t;
                a[i + j + half] = u + lp2 - t;
            }
        }
    }
    const uint64_t scale = pl.n_inv_r2;
    for (int i = 0; i < NTT_LEN; ++i) {
        uint64_t m = mont_mul_lazy(a[i], scale, lp, lni);
        a[i] = (m >= lp) ? (m - lp) : m;
    }
}

struct CrtConsts2 {
    u128 mod_prod{};
    u128 half_prod{};
    uint64_t neg_inv1{};
    uint64_t inv_p0_mod_p1_mont{};

    void init() {
        if (mod_mul_slow(P0 % P1, INV_P0_MOD_P1, P1) != 1ULL) {
            throw std::logic_error("INV_P0_MOD_P1 verification failed");
        }
        mod_prod = static_cast<u128>(P0) * P1;
        half_prod = mod_prod >> 1;
        neg_inv1 = compute_neg_inv64(P1);
        inv_p0_mod_p1_mont = mont_encode_slow(INV_P0_MOD_P1, P1);
    }

    inline i128 reconstruct_signed(uint64_t r0, uint64_t r1, int& overflow_flag) const {
        uint64_t r0_mod1 = (r0 >= P1) ? (r0 - P1) : r0;
        uint64_t diff1 = mod_sub(r1, r0_mod1, P1);
        uint64_t u1 = mont_mul_strict(diff1, inv_p0_mod_p1_mont, P1, neg_inv1);
        u128 x = static_cast<u128>(r0) + static_cast<u128>(u1) * P0;
        i128 val = (x <= half_prod) ? static_cast<i128>(x)
                                    : -static_cast<i128>(mod_prod - x);
        constexpr i128 SAFE_LIM = static_cast<i128>(1) << 118;
        if (val <= -SAFE_LIM || val >= SAFE_LIM) {
            overflow_flag = 1;
        }
        return val;
    }
};

// Direct textbook O(K^2) 256-bit definition of quarticEvenIntSeq / quarticOddIntSeq for spot checks.
void naive_quartic_pair(
    const int64_t* heA, const int64_t* heB,
    const int64_t* hoA, const int64_t* hoB,
    bool is_diag,
    std::array<i128, N_DEG>& outEv,
    std::array<i128, N_DEG>& outOd
) {
    std::array<i128, N_DEG> aS{}, dS{}, aSq{}, dSq{}, adPr{}, sumAD{};
    for (int k = 0; k < N_DEG; ++k) {
        aS[k] = (static_cast<i128>(heA[k]) * heB[k]) >> 10;
        dS[k] = (static_cast<i128>(hoA[k]) * hoB[k]) >> 10;
    }
    for (int k = 0; k < N_DEG; ++k) {
        U256 sAA = u256_zero(), sDD = u256_zero(), sAD = u256_zero();
        for (int d = 0; d <= k; ++d) {
            sAA = u256_add(sAA, u256_from_i128(aS[d] * aS[k - d]));
            sDD = u256_add(sDD, u256_from_i128(dS[d] * dS[k - d]));
            sAD = u256_add(sAD, u256_from_i128(aS[d] * dS[k - d]));
        }
        aSq[k] = u256_ashr_to_i128(sAA, 54);
        dSq[k] = u256_ashr_to_i128(sDD, 54);
        adPr[k] = u256_ashr_to_i128(sAD, 54);
    }
    for (int k = 0; k < N_DEG; ++k) {
        i128 uD2 = (k == 0) ? 0 : dSq[k - 1];
        sumAD[k] = aSq[k] + uD2;
    }
    int64_t wt_ev = is_diag ? 4 : 8;
    int64_t wt_od = is_diag ? 1 : 2;
    for (int k = 0; k < N_DEG; ++k) {
        U256 cEv = u256_zero(), sSq = u256_zero(), pSq = u256_zero();
        for (int d = 0; d <= k; ++d) {
            i128 x1 = adPr[d], y1 = sumAD[k - d];
            bool neg1 = (x1 < 0) ^ (y1 < 0);
            u128 ux1 = (x1 < 0) ? (u128(0) - u128(x1)) : u128(x1);
            u128 uy1 = (y1 < 0) ? (u128(0) - u128(y1)) : u128(y1);
            U256 ux1_256{{uint64_t(ux1), uint64_t(ux1 >> 64), 0, 0}};
            U256 p1_lo = u256_mul_u64_unsigned(ux1_256, uint64_t(uy1));
            U256 p1_hi = u256_mul_u64_unsigned(ux1_256, uint64_t(uy1 >> 64));
            U256 p1_hi_sh{{0, p1_hi.w[0], p1_hi.w[1], p1_hi.w[2]}};
            U256 prod1 = u256_add(p1_lo, p1_hi_sh);
            cEv = u256_add(cEv, neg1 ? u256_neg(prod1) : prod1);

            i128 x2 = sumAD[d], y2 = sumAD[k - d];
            bool neg2 = (x2 < 0) ^ (y2 < 0);
            u128 ux2 = (x2 < 0) ? (u128(0) - u128(x2)) : u128(x2);
            u128 uy2 = (y2 < 0) ? (u128(0) - u128(y2)) : u128(y2);
            U256 ux2_256{{uint64_t(ux2), uint64_t(ux2 >> 64), 0, 0}};
            U256 p2_lo = u256_mul_u64_unsigned(ux2_256, uint64_t(uy2));
            U256 p2_hi = u256_mul_u64_unsigned(ux2_256, uint64_t(uy2 >> 64));
            U256 p2_hi_sh{{0, p2_hi.w[0], p2_hi.w[1], p2_hi.w[2]}};
            U256 prod2 = u256_add(p2_lo, p2_hi_sh);
            sSq = u256_add(sSq, neg2 ? u256_neg(prod2) : prod2);

            i128 uD2_kd = (k - d == 0) ? 0 : dSq[k - d - 1];
            i128 x3 = aSq[d], y3 = uD2_kd;
            bool neg3 = (x3 < 0) ^ (y3 < 0);
            u128 ux3 = (x3 < 0) ? (u128(0) - u128(x3)) : u128(x3);
            u128 uy3 = (y3 < 0) ? (u128(0) - u128(y3)) : u128(y3);
            U256 ux3_256{{uint64_t(ux3), uint64_t(ux3 >> 64), 0, 0}};
            U256 p3_lo = u256_mul_u64_unsigned(ux3_256, uint64_t(uy3));
            U256 p3_hi = u256_mul_u64_unsigned(ux3_256, uint64_t(uy3 >> 64));
            U256 p3_hi_sh{{0, p3_hi.w[0], p3_hi.w[1], p3_hi.w[2]}};
            U256 prod3 = u256_add(p3_lo, p3_hi_sh);
            pSq = u256_add(pSq, neg3 ? u256_neg(prod3) : prod3);
        }
        outEv[k] = u256_ashr_to_i128(u256_mul_small_signed(cEv, wt_ev), 54);
        U256 odComb = u256_add(sSq, u256_mul_small_signed(pSq, 4));
        outOd[k] = u256_ashr_to_i128(u256_mul_small_signed(odComb, wt_od), 54);
    }
}

struct NttWorkspace {
    alignas(64) uint64_t A[2][NTT_LEN];
    alignas(64) uint64_t B[2][NTT_LEN];
    alignas(64) uint64_t C[2][NTT_LEN];
    alignas(64) uint64_t R1[2][NTT_LEN];
    alignas(64) uint64_t R2[2][NTT_LEN];
    alignas(64) uint64_t R3[2][NTT_LEN];
    alignas(64) int64_t aS[N_DEG];
    alignas(64) int64_t dS[N_DEG];
    alignas(64) int64_t aSq[N_DEG];
    alignas(64) int64_t dSq[N_DEG];
    alignas(64) int64_t adPr[N_DEG];
};

inline bool fits_i61_safe(i128 v) {
    constexpr i128 lim = static_cast<i128>(1) << 61;
    return v > -lim && v < lim;
}

inline bool fits_i116_safe(i128 v) {
    constexpr i128 lim = static_cast<i128>(1) << 116;
    return v > -lim && v < lim;
}

TM_HOT_TARGET
void ntt_quartic_pair_i64(
    const std::array<NttPlan, 2>& plans,
    const CrtConsts2& crt,
    NttWorkspace& ws,
    const int64_t* __restrict__ heA, const int64_t* __restrict__ heB,
    const int64_t* __restrict__ hoA, const int64_t* __restrict__ hoB,
    bool is_diag,
    int64_t* __restrict__ outEv64,
    int64_t* __restrict__ outOd64,
    int& overflow_flag
) {
    for (int k = 0; k < N_DEG; ++k) {
        i128 as_v = (static_cast<i128>(heA[k]) * heB[k]) >> 10;
        i128 ds_v = (static_cast<i128>(hoA[k]) * hoB[k]) >> 10;
        if (!fits_i61_safe(as_v) || !fits_i61_safe(ds_v)) overflow_flag = 1;
        ws.aS[k] = static_cast<int64_t>(as_v);
        ws.dS[k] = static_cast<int64_t>(ds_v);
    }
    for (int m = 0; m < 2; ++m) {
        const auto& pl = plans[m];
        const uint64_t p = pl.p;
        const uint64_t ni = pl.neg_inv;
        for (int k = 0; k < N_DEG; ++k) {
            ws.A[m][k] = pl.i64_to_mod(ws.aS[k]);
            ws.B[m][k] = pl.i64_to_mod(ws.dS[k]);
        }
        std::memset(&ws.A[m][N_DEG], 0, (NTT_LEN - N_DEG) * sizeof(uint64_t));
        std::memset(&ws.B[m][N_DEG], 0, (NTT_LEN - N_DEG) * sizeof(uint64_t));
        ntt_dif(pl, ws.A[m]);
        ntt_dif(pl, ws.B[m]);
        for (int i = 0; i < NTT_LEN; ++i) {
            uint64_t fa = ws.A[m][i], fd = ws.B[m][i];
            ws.R1[m][i] = mont_mul_lazy(fa, fa, p, ni);
            ws.R2[m][i] = mont_mul_lazy(fd, fd, p, ni);
            ws.R3[m][i] = mont_mul_lazy(fa, fd, p, ni);
        }
        ntt_dit(pl, ws.R1[m]);
        ntt_dit(pl, ws.R2[m]);
        ntt_dit(pl, ws.R3[m]);
    }
    for (int k = 0; k < N_DEG; ++k) {
        i128 a2 = crt.reconstruct_signed(ws.R1[0][k], ws.R1[1][k], overflow_flag) >> 54;
        i128 d2 = crt.reconstruct_signed(ws.R2[0][k], ws.R2[1][k], overflow_flag) >> 54;
        i128 ad = crt.reconstruct_signed(ws.R3[0][k], ws.R3[1][k], overflow_flag) >> 54;
        if (!fits_i61_safe(a2) || !fits_i61_safe(d2) || !fits_i61_safe(ad)) overflow_flag = 1;
        ws.aSq[k] = static_cast<int64_t>(a2);
        ws.dSq[k] = static_cast<int64_t>(d2);
        ws.adPr[k] = static_cast<int64_t>(ad);
    }

    for (int m = 0; m < 2; ++m) {
        const auto& pl = plans[m];
        const uint64_t p = pl.p;
        const uint64_t p2 = p << 1;
        const uint64_t ni = pl.neg_inv;
        ws.B[m][0] = 0;
        for (int k = 0; k < N_DEG; ++k) {
            ws.A[m][k] = pl.i64_to_mod(ws.aSq[k]);
            if (k + 1 < N_DEG) {
                ws.B[m][k + 1] = pl.i64_to_mod(ws.dSq[k]);
            }
            ws.C[m][k] = pl.i64_to_mod(ws.adPr[k]);
        }
        std::memset(&ws.A[m][N_DEG], 0, (NTT_LEN - N_DEG) * sizeof(uint64_t));
        std::memset(&ws.B[m][N_DEG], 0, (NTT_LEN - N_DEG) * sizeof(uint64_t));
        std::memset(&ws.C[m][N_DEG], 0, (NTT_LEN - N_DEG) * sizeof(uint64_t));
        ntt_dif(pl, ws.A[m]);
        ntt_dif(pl, ws.B[m]);
        ntt_dif(pl, ws.C[m]);
        for (int i = 0; i < NTT_LEN; ++i) {
            uint64_t fa2 = ws.A[m][i];
            uint64_t fud2 = ws.B[m][i];
            uint64_t fad = ws.C[m][i];
            uint64_t fsum = fa2 + fud2;
            if (fsum >= p2) fsum -= p2;
            ws.R1[m][i] = mont_mul_lazy(fad, fsum, p, ni);
            uint64_t s2 = mont_mul_lazy(fsum, fsum, p, ni);
            uint64_t pr = mont_mul_lazy(fa2, fud2, p, ni);
            uint64_t pr2 = (pr >= p2) ? (pr - p2) : pr;
            pr2 += pr2;
            if (pr2 >= p2) pr2 -= p2;
            pr2 += pr2;
            if (pr2 >= p2) pr2 -= p2;
            ws.R2[m][i] = s2 + pr2; // < 4p, valid input for ntt_dit
        }
        ntt_dit(pl, ws.R1[m]);
        ntt_dit(pl, ws.R2[m]);
    }

    const int64_t wt_ev = is_diag ? 4 : 8;
    const int64_t wt_od = is_diag ? 1 : 2;
    for (int k = 0; k < N_DEG; ++k) {
        i128 cev = crt.reconstruct_signed(ws.R1[0][k], ws.R1[1][k], overflow_flag);
        i128 cod = crt.reconstruct_signed(ws.R2[0][k], ws.R2[1][k], overflow_flag);
        i128 ev = (cev * wt_ev) >> 54;
        i128 od = (cod * wt_od) >> 54;
        if (!fits_i61_safe(ev) || !fits_i61_safe(od)) overflow_flag = 1;
        outEv64[k] = static_cast<int64_t>(ev);
        outOd64[k] = static_cast<int64_t>(od);
    }
}

constexpr int BTILE = 32;
constexpr int KBLK = 64;

TM_HOT_TARGET
void accum_nb_tile(
    int bLen,
    const int64_t* __restrict__ ve_tile,
    const int64_t* __restrict__ vo_tile,
    const int64_t (* __restrict__ mEvTile)[N_DEG],
    const int64_t (* __restrict__ mOdTile)[N_DEG],
    i128* __restrict__ accE,
    i128* __restrict__ accO
) {
    for (int k0 = 0; k0 < N_DEG; k0 += KBLK) {
        const int kCnt = std::min(KBLK, N_DEG - k0);
        for (int q = 0; q < N_RANK; ++q) {
            i128* __restrict__ dstE = &accE[q * N_DEG + k0];
            for (int b = 0; b < bLen; ++b) {
                const int64_t vqE = ve_tile[b * N_RANK + q];
                if (vqE == 0) continue;
                const int64_t* __restrict__ me = &mEvTile[b][k0];
                for (int k = 0; k < kCnt; ++k) {
                    dstE[k] += static_cast<i128>(vqE) * me[k];
                }
            }
            i128* __restrict__ dstO = &accO[q * N_DEG + k0];
            for (int b = 0; b < bLen; ++b) {
                const int64_t vqO = vo_tile[b * N_RANK + q];
                if (vqO == 0) continue;
                const int64_t* __restrict__ mo = &mOdTile[b][k0];
                for (int k = 0; k < kCnt; ++k) {
                    dstO[k] += static_cast<i128>(vqO) * mo[k];
                }
            }
        }
    }
}

} // namespace

int main(int argc, char** argv) {
    try {
        if (argc < 5) {
            std::cerr << "Usage: verify <tables.bin> <nLo> <count> <out.txt> [--naive-spot-check]\n";
            return 2;
        }
        std::string bin_path = argv[1];
        int nLo = std::stoi(argv[2]);
        int count = std::stoi(argv[3]);
        std::string out_path = argv[4];
        bool spot_check = (argc >= 6 && std::string(argv[5]) == "--naive-spot-check");

        if (nLo < 0 || count < 0 || nLo + count > N_INNER) {
            std::cerr << "Invalid band range nLo=" << nLo << " count=" << count << "\n";
            return 1;
        }

        std::ifstream ifs(bin_path, std::ios::binary);
        if (!ifs) {
            std::cerr << "Cannot open binary input " << bin_path << "\n";
            return 1;
        }
        uint64_t hdr[5]{};
        ifs.read(reinterpret_cast<char*>(hdr), sizeof(hdr));
        if (!ifs || hdr[0] != MAGIC_HEADER || hdr[1] != N_INNER || hdr[2] != N_DEG ||
            hdr[3] != N_RANK || hdr[4] != N_PENG) {
            std::cerr << "Invalid binary table header\n";
            return 1;
        }

        std::vector<int64_t> he(N_INNER * N_DEG);
        std::vector<int64_t> ho(N_INNER * N_DEG);
        std::vector<int64_t> ve(N_INNER * N_RANK);
        std::vector<int64_t> vo(N_INNER * N_RANK);
        std::vector<int64_t> ue(N_DEG * N_RANK);
        std::vector<int64_t> uo(N_DEG * N_RANK);
        std::vector<int64_t> peng_q1(N_PENG);

        auto read_vec = [&](std::vector<int64_t>& v) {
            ifs.read(reinterpret_cast<char*>(v.data()), static_cast<std::streamsize>(v.size() * sizeof(int64_t)));
            if (!ifs) throw std::runtime_error("Truncated binary table input");
        };
        read_vec(he);
        read_vec(ho);
        read_vec(ve);
        read_vec(vo);
        read_vec(ue);
        read_vec(uo);
        read_vec(peng_q1);
        char extra = 0;
        if (ifs.read(&extra, 1)) {
            std::cerr << "Trailing bytes in binary table input\n";
            return 1;
        }

        // Verify input table magnitudes (< 2^38) so all NTT & i128 bounds hold unconditionally.
        constexpr int64_t MAX_TABLE_MAG = (1LL << 38);
        auto check_table_bounds = [&](const std::vector<int64_t>& v, const char* name) {
            for (int64_t x : v) {
                if (x <= -MAX_TABLE_MAG || x >= MAX_TABLE_MAG) {
                    throw std::overflow_error(std::string("Table magnitude bound exceeded in ") + name);
                }
            }
        };
        check_table_bounds(he, "he");
        check_table_bounds(ho, "ho");
        check_table_bounds(ve, "ve");
        check_table_bounds(vo, "vo");
        check_table_bounds(ue, "ue");
        check_table_bounds(uo, "uo");

        std::array<NttPlan, 2> plans{};
        plans[0].init(P0, G0);
        plans[1].init(P1, G1);
        CrtConsts2 crt{};
        crt.init();

        if (spot_check) {
            NttWorkspace ws{};
            const std::pair<int, int> pairs[] = {{0, 0}, {0, 1}, {5, 12}, {100, 105}};
            for (auto [ia, ib] : pairs) {
                std::array<i128, N_DEG> e1{}, o1{};
                std::array<int64_t, N_DEG> e2{}, o2{};
                int ovf = 0;
                naive_quartic_pair(&he[ia * N_DEG], &he[ib * N_DEG], &ho[ia * N_DEG], &ho[ib * N_DEG], ia == ib, e1, o1);
                ntt_quartic_pair_i64(plans, crt, ws, &he[ia * N_DEG], &he[ib * N_DEG], &ho[ia * N_DEG], &ho[ib * N_DEG], ia == ib, e2.data(), o2.data(), ovf);
                if (ovf != 0) {
                    std::cerr << "Overflow flag raised during spot check\n";
                    return 1;
                }
                for (int k = 0; k < N_DEG; ++k) {
                    if (e1[k] != static_cast<i128>(e2[k]) || o1[k] != static_cast<i128>(o2[k])) {
                        std::cerr << "NTT vs naive mismatch at pair (" << ia << "," << ib << ") k=" << k << "\n";
                        return 1;
                    }
                }
            }
            std::cout << "spot_check_pairs=4 status=exact_match\n";
        }

        // Precompute outerMatEvenInt[a][nA] and outerMatOddInt[a][nA] (1472 x 633)
        std::vector<int64_t> matEv(N_DEG * N_INNER, 0);
        std::vector<int64_t> matOd(N_DEG * N_INNER, 0);
        #pragma omp parallel for schedule(static)
        for (int a = 0; a < N_DEG; ++a) {
            const int64_t* ue_a = &ue[a * N_RANK];
            const int64_t* uo_a = &uo[a * N_RANK];
            for (int nA = nLo; nA < nLo + count; ++nA) {
                const int64_t* ve_n = &ve[nA * N_RANK];
                const int64_t* vo_n = &vo[nA * N_RANK];
                i128 se = 0, so = 0;
                for (int q = 0; q < N_RANK; ++q) {
                    se += static_cast<i128>(ue_a[q]) * ve_n[q];
                    so += static_cast<i128>(uo_a[q]) * vo_n[q];
                }
                i128 ge = se >> 10;
                i128 go = so >> 10;
                int64_t ge64 = static_cast<int64_t>(ge);
                int64_t go64 = static_cast<int64_t>(go);
                if (static_cast<i128>(ge64) != ge || static_cast<i128>(go64) != go) {
                    std::abort();
                }
                matEv[a * N_INNER + nA] = ge64;
                matOd[a * N_INNER + nA] = go64;
            }
        }

        // Accumulate bEvRaw[a][k] and bOdRaw[a][k] (0 <= a < 1472, 0 <= k < 1472 - a) in chunks of 16 rows.
        std::vector<U256> bEvRaw(N_DEG * N_DEG, u256_zero());
        std::vector<U256> bOdRaw(N_DEG * N_DEG, u256_zero());

        constexpr int CHUNK = 16;
        std::vector<i128> chunkTE128(CHUNK * N_RANK * N_DEG);
        std::vector<i128> chunkTO128(CHUNK * N_RANK * N_DEG);
        std::vector<int64_t> chunkTE64(CHUNK * N_RANK * N_DEG);
        std::vector<int64_t> chunkTO64(CHUNK * N_RANK * N_DEG);

        for (int cStart = 0; cStart < count; cStart += CHUNK) {
            int cLen = std::min(CHUNK, count - cStart);
            std::array<int, CHUNK> rowFits64{};
            rowFits64.fill(1);
            int rowOverflow = 0;

            #pragma omp parallel reduction(|:rowOverflow)
            {
                auto ws = std::make_unique<NttWorkspace>();
                std::vector<i128> accE(N_RANK * N_DEG);
                std::vector<i128> accO(N_RANK * N_DEG);
                alignas(64) int64_t mEvTile[BTILE][N_DEG];
                alignas(64) int64_t mOdTile[BTILE][N_DEG];

                #pragma omp for schedule(dynamic, 1)
                for (int r = 0; r < cLen; ++r) {
                    int nA = nLo + cStart + r;
                    std::fill(accE.begin(), accE.end(), static_cast<i128>(0));
                    std::fill(accO.begin(), accO.end(), static_cast<i128>(0));
                    for (int nB0 = nA; nB0 < N_INNER; nB0 += BTILE) {
                        int bLen = std::min(BTILE, N_INNER - nB0);
                        for (int b = 0; b < bLen; ++b) {
                            int nB = nB0 + b;
                            ntt_quartic_pair_i64(
                                plans, crt, *ws,
                                &he[nA * N_DEG], &he[nB * N_DEG],
                                &ho[nA * N_DEG], &ho[nB * N_DEG],
                                nA == nB,
                                mEvTile[b], mOdTile[b],
                                rowOverflow
                            );
                        }
                        accum_nb_tile(
                            bLen,
                            &ve[nB0 * N_RANK],
                            &vo[nB0 * N_RANK],
                            mEvTile, mOdTile,
                            accE.data(), accO.data()
                        );
                    }
                    i128* outE128 = &chunkTE128[r * N_RANK * N_DEG];
                    i128* outO128 = &chunkTO128[r * N_RANK * N_DEG];
                    int64_t* outE64 = &chunkTE64[r * N_RANK * N_DEG];
                    int64_t* outO64 = &chunkTO64[r * N_RANK * N_DEG];
                    int fits = 1;
                    for (int idx = 0; idx < N_RANK * N_DEG; ++idx) {
                        i128 ve_sh = accE[idx] >> 32;
                        i128 vo_sh = accO[idx] >> 32;
                        if (!fits_i116_safe(ve_sh) || !fits_i116_safe(vo_sh)) {
                            rowOverflow = 1;
                        }
                        outE128[idx] = ve_sh;
                        outO128[idx] = vo_sh;
                        if (fits_i61_safe(ve_sh) && fits_i61_safe(vo_sh)) {
                            outE64[idx] = static_cast<int64_t>(ve_sh);
                            outO64[idx] = static_cast<int64_t>(vo_sh);
                        } else {
                            fits = 0;
                        }
                    }
                    rowFits64[r] = fits;
                }
            }
            if (rowOverflow != 0) {
                throw std::overflow_error("Fixed-point / CRT safety headroom bound exceeded");
            }

            // Fold this chunk of cLen rows into bEvRaw[a][k] and bOdRaw[a][k].
            #pragma omp parallel for schedule(dynamic, 4)
            for (int a = 0; a < N_DEG; ++a) {
                int keepK = N_DEG - a;
                const int64_t* ue_a = &ue[a * N_RANK];
                const int64_t* uo_a = &uo[a * N_RANK];
                U256* bE_a = &bEvRaw[a * N_DEG];
                U256* bO_a = &bOdRaw[a * N_DEG];
                std::vector<i128> dotBuf(keepK);
                for (int r = 0; r < cLen; ++r) {
                    int nA = nLo + cStart + r;
                    int64_t ge64 = matEv[a * N_INNER + nA];
                    if (ge64 != 0) {
                        std::fill(dotBuf.begin(), dotBuf.end(), static_cast<i128>(0));
                        i128* __restrict__ dst = dotBuf.data();
                        if (rowFits64[r]) {
                            const int64_t* tE64_r = &chunkTE64[r * N_RANK * N_DEG];
                            for (int q = 0; q < N_RANK; ++q) {
                                int64_t uq = ue_a[q];
                                if (uq == 0) continue;
                                const int64_t* __restrict__ row_q = &tE64_r[q * N_DEG];
                                for (int k = 0; k < keepK; ++k) {
                                    dst[k] += static_cast<i128>(uq) * row_q[k];
                                }
                            }
                        } else {
                            const i128* tE128_r = &chunkTE128[r * N_RANK * N_DEG];
                            for (int q = 0; q < N_RANK; ++q) {
                                int64_t uq = ue_a[q];
                                if (uq == 0) continue;
                                const i128* __restrict__ row_q = &tE128_r[q * N_DEG];
                                for (int k = 0; k < keepK; ++k) {
                                    dst[k] += static_cast<i128>(uq) * row_q[k];
                                }
                            }
                        }
                        for (int k = 0; k < keepK; ++k) {
                            i128 pEv = dst[k] >> 32;
                            bE_a[k] = u256_add(bE_a[k], u256_from_i128(static_cast<i128>(ge64) * pEv));
                        }
                    }
                    int64_t go64 = matOd[a * N_INNER + nA];
                    if (go64 != 0) {
                        std::fill(dotBuf.begin(), dotBuf.end(), static_cast<i128>(0));
                        i128* __restrict__ dst = dotBuf.data();
                        if (rowFits64[r]) {
                            const int64_t* tO64_r = &chunkTO64[r * N_RANK * N_DEG];
                            for (int q = 0; q < N_RANK; ++q) {
                                int64_t uq = uo_a[q];
                                if (uq == 0) continue;
                                const int64_t* __restrict__ row_q = &tO64_r[q * N_DEG];
                                for (int k = 0; k < keepK; ++k) {
                                    dst[k] += static_cast<i128>(uq) * row_q[k];
                                }
                            }
                        } else {
                            const i128* tO128_r = &chunkTO128[r * N_RANK * N_DEG];
                            for (int q = 0; q < N_RANK; ++q) {
                                int64_t uq = uo_a[q];
                                if (uq == 0) continue;
                                const i128* __restrict__ row_q = &tO128_r[q * N_DEG];
                                for (int k = 0; k < keepK; ++k) {
                                    dst[k] += static_cast<i128>(uq) * row_q[k];
                                }
                            }
                        }
                        for (int k = 0; k < keepK; ++k) {
                            i128 pOd = dst[k] >> 32;
                            bO_a[k] = u256_add(bO_a[k], u256_from_i128(static_cast<i128>(go64) * pOd));
                        }
                    }
                }
            }
        }

        // Precompute quantPengPowSeq[0..2943][0..1471]
        std::vector<i128> qPow(2 * N_DEG * N_DEG, 0);
        qPow[0] = (static_cast<i128>(1) << 54);
        const i128 half54 = (static_cast<i128>(1) << 53);
        for (int j = 0; j < 2 * N_DEG - 1; ++j) {
            const i128* prev = &qPow[j * N_DEG];
            i128* nxt = &qPow[(j + 1) * N_DEG];
            for (int k = 0; k < N_DEG; ++k) {
                int lim = std::min(N_PENG - 1, k);
                U256 s = u256_from_i128(half54);
                for (int m = 0; m <= lim; ++m) {
                    s = u256_add(s, u256_from_i128(prev[k - m] * static_cast<i128>(peng_q1[m])));
                }
                nxt[k] = u256_ashr_to_i128(s, 54);
            }
        }

        // Final contraction: miniBandIntSeq(nLo, count, k) for k = 0..1471.
        std::vector<U256> totalSeq(N_DEG, u256_zero());
        #pragma omp parallel
        {
            std::vector<U256> localSeq(N_DEG, u256_zero());
            std::vector<i128> bEv54(N_DEG, 0), bOd54(N_DEG, 0);
            #pragma omp for schedule(dynamic, 4)
            for (int a = 0; a < N_DEG; ++a) {
                int keepK = N_DEG - a;
                for (int k = 0; k < keepK; ++k) {
                    bEv54[k] = u256_ashr_to_i128(bEvRaw[a * N_DEG + k], 54);
                    bOd54[k] = u256_ashr_to_i128(bOdRaw[a * N_DEG + k], 54);
                }
                const i128* qEv = &qPow[(2 * a) * N_DEG];
                const i128* qOd = &qPow[(2 * a + 1) * N_DEG];
                for (int m = 0; m < keepK; ++m) {
                    U256 sOd = u256_zero(), sEv = u256_zero();
                    for (int d = 0; d <= m; ++d) {
                        sOd = u256_add(sOd, u256_from_i128(bOd54[d] * qOd[m - d]));
                        sEv = u256_add(sEv, u256_from_i128(bEv54[d] * qEv[m - d]));
                    }
                    U256 diff = u256_sub(sOd, sEv);
                    localSeq[a + m] = u256_add(localSeq[a + m], diff);
                }
            }
            #pragma omp critical
            {
                for (int k = 0; k < N_DEG; ++k) {
                    totalSeq[k] = u256_add(totalSeq[k], localSeq[k]);
                }
            }
        }

        std::ofstream ofs(out_path);
        if (!ofs) {
            std::cerr << "Cannot open output file " << out_path << "\n";
            return 1;
        }
        for (int k = 0; k < N_DEG; ++k) {
            i128 val = u256_to_i128_checked(totalSeq[k]);
            ofs << i128_to_string(val) << "\n";
        }
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "ERROR: " << ex.what() << "\n";
        return 1;
    }
}
