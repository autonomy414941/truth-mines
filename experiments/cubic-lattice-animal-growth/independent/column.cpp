// column.cpp
//
// Column (backward) power test for a lower bound on the growth constant
// lambda of site animals on the simple cubic lattice (polycubes counted up to
// translation). The window automaton is the one of independent.cpp, included
// unchanged below with its main() renamed; only the power iteration differs.
//
// Build:  g++ -std=c++20 -O3 -march=native -fopenmp -o column column.cpp
//         (independent.cpp must sit next to column.cpp)
// Run:    ./column a b w sites parts num den scans [scale-bits]
//             1 <= num, den <= 10^6, 38 <= scale-bits <= 54 (default 38)
//         ./column --controls
// Exit:   0 certificate found, 1 no certificate within `scans` steps,
//         2 usage or internal error, 3 a control failed.
//
// What an ACCEPTED line proves
// ----------------------------
// Parts (1) and (2) of independent.cpp give, for the automaton its
// enumerate() builds (breadth-first from the root, index 0, so every state
// is reachable from the root),
//     A(z) = sum_n a_n z^n  >=  z sum_{s>=0} T(z)^s[root][root]
// coefficientwise, where T(z)[i][j] adds z for the occupied step i -> j and
// 1 for the empty one.
//
// (C1) Column step. Put z0 = den/num and T = T(z0). For a state i let e and o
//      be its empty and occupied successors; a rejected step contributes
//      nothing. Then (T x)_i = x_e + z0 x_o, and the program computes
//          F(x)_i = min(C, x_e + floor(den * x_o / num)),
//      with the cap C = 32 U = 2^(s+5) for the scale U = 2^s below. For
//      integer x >= 0 this gives 0 <= F(x) <= T x. T is entrywise
//      nonnegative, so x <= y implies T x <= T y, and induction on k gives
//      F^k(x) <= T^k x for every k.
//
// (C2) Positive means co-accessible. Start from u(0) = U e_root, U = 2^s,
//      s = scale-bits in [38, 54] (default 38, which gives U = 2^38 and
//      C = 2^43), with no rescaling: u(t) = F^t(u(0)) <= U T^t e_root, so
//      u(t)_i > 0 forces a path i -> root. No trimming is needed: states that cannot
//      return to the root stay 0.
//
// (C3) Block test. For j = 0, 16, 32, ... let v = u(j) and w = u(j+16) =
//      F^16(v). ACCEPT when v != 0 and w_i > v_i for every i with v_i > 0.
//      Then c = min_{v_i > 0} w_i / v_i > 1 and T^16 v >= w >= c v (off the
//      support v_i = 0).
//
// (C4) Strictness. Every entry of T(z)^16 is a polynomial of degree <= 16
//      with nonnegative coefficients, so T(z)^16 >= (z/z0)^16 T(z0)^16 for
//      0 < z <= z0. Put z1 = z0 c^(-1/16) < z0. Then T(z1)^16 v >= v, hence
//      T(z1)^(16k) v >= v for all k. Fix i with v_i > 0. For each k some j
//      with v_j > 0 has T(z1)^(16k)[i][j] >= v_i / |v|_1. A path root -> i
//      (every state is accessible) and a path j -> root (C2) have positive
//      weight at z1, and one such j serves infinitely many k, so
//      T(z1)^s[root][root] stays above a positive constant for infinitely
//      many s. The series diverges at z1, so 1/lambda <= z1 and
//          lambda >= (num/den) c^(1/16) > num/den.
//
// Overflow. Every vector entry lies in [0, C] with C = 2^(s+5) <= 2^59, so
// it fits in 64 bits: U <= C and F clamps. Inside F, den * x_o <= 10^6 * 2^59
// < 2^79 is formed in 128 bits, and the quotient plus x_e stays below 2^80
// in 128 bits before the clamp to C. The margin w_i - v_i is taken only
// when w_i > v_i. The ratio comparison multiplies two values <= C in 128
// bits (< 2^118). State indices are 32-bit: enumerate() stops at 2^31 - 1
// states. The floor and the clamp only lower F(x), which (C1) allows for
// every scale; a clamped snapshot entry cannot grow, so the cap can only
// cost a certificate, never fake one. A larger scale only makes the floor
// lose relatively less.

#include <algorithm>
#include <array>
#include <bit>
#include <cerrno>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <string>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

#define main independent_main
#include "independent.cpp"
#undef main

namespace {

constexpr u64 kMaxRational = 1000000;  // largest num and den the CLI accepts

// scale-bits s: the column starts from 2^s e_root and is clamped at 32 * 2^s.
constexpr int kDefaultScaleBits = 38;
constexpr int kMinScaleBits = 38;
constexpr int kMaxScaleBits = 54;
constexpr int kCapShift = 5;  // C = 2^kCapShift U
constexpr u64 scaleStart(int bits) { return u64{1} << bits; }
constexpr u64 scaleCap(int bits) { return u64{1} << (bits + kCapShift); }

static_assert(kBlock == 16);
static_assert(scaleStart(kDefaultScaleBits) == kStart && scaleCap(kDefaultScaleBits) == kCap,
              "the default scale is the one of independent.cpp");
static_assert(kMaxScaleBits + kCapShift <= 59, "column entries stay <= 2^59");
static_assert(static_cast<u128>(scaleCap(kMaxScaleBits)) * kMaxRational + scaleCap(kMaxScaleBits) <
                  (static_cast<u128>(1) << 80),
              "F(x)_i stays below 2^80 in 128 bits before the clamp");
static_assert(2 * (kMaxScaleBits + kCapShift) < 128, "a product of two column entries fits in 128 bits");

// next = F(cur); returns how many values were clamped to cap.
u64 columnStep(const Automaton& g, const std::vector<u64>& cur, std::vector<u64>& next, u64 num, u64 den,
               u64 cap) {
    const i64 n = static_cast<i64>(g.size());
    u64 clamped = 0;
#pragma omp parallel for schedule(static) reduction(+ : clamped)
    for (i64 i = 0; i < n; ++i) {
        const u32 e = g.succ[2 * i];
        const u32 o = g.succ[2 * i + 1];
        u128 value = 0;
        if (e != kReject) value += cur[e];
        if (o != kReject) value += static_cast<u128>(cur[o]) * den / num;  // floor
        if (value > cap) {
            value = cap;
            ++clamped;
        }
        next[i] = static_cast<u64>(value);
    }
    return clamped;
}

struct ColumnCertificate {
    bool accepted = false;
    bool died = false;  // the column vector became zero
    u64 stepsRun = 0;
    u64 snapshotStep = 0;  // j
    u64 compareStep = 0;   // j + 16
    u64 support = 0;       // positive coordinates of v = u(j)
    u64 margin = 0;        // min over the support of w_i - v_i
    u64 ratioNum = 0;      // min over the support of w_i / v_i
    u64 ratioDen = 0;
    u64 clamped = 0;  // values clamped to the cap over the whole run
    u64 lastSupport = 0, lastStalled = 0, lastLargestStalled = 0, lastMax = 0;
};

struct BlockVectors {
    std::vector<u64> v, w;  // u(j) and u(j+16) of the accepted block
};

ColumnCertificate certifyColumn(const Automaton& g, u64 num, u64 den, u64 scans, int scaleBits, bool verbose,
                                BlockVectors* keep = nullptr) {
    const auto t0 = std::chrono::steady_clock::now();
    const i64 m = static_cast<i64>(g.size());
    const u64 cap = scaleCap(scaleBits);
    std::vector<u64> snap(g.size(), 0), cur(g.size(), 0), tmp(g.size(), 0);
    snap[0] = scaleStart(scaleBits);
    ColumnCertificate c;
    while (c.stepsRun + kBlock <= scans) {
        c.clamped += columnStep(g, snap, cur, num, den, cap);
        for (int k = 1; k < kBlock; ++k) {
            c.clamped += columnStep(g, cur, tmp, num, den, cap);
            cur.swap(tmp);
        }
        c.stepsRun += kBlock;

        u64 support = 0, stalled = 0, largestStalled = 0, top = 0, margin = ~u64{0};
#pragma omp parallel for schedule(static) reduction(+ : support, stalled) reduction(max : largestStalled, top) \
    reduction(min : margin)
        for (i64 i = 0; i < m; ++i) {
            top = std::max(top, cur[i]);
            if (snap[i] == 0) continue;
            ++support;
            if (cur[i] <= snap[i]) {
                ++stalled;
                largestStalled = std::max(largestStalled, snap[i]);
            } else {
                margin = std::min(margin, cur[i] - snap[i]);
            }
        }
        c.lastSupport = support;
        c.lastStalled = stalled;
        c.lastLargestStalled = largestStalled;
        c.lastMax = top;
        const bool grew = support > 0 && stalled == 0;
        if (verbose && (c.stepsRun % 256 == 0 || grew)) {
            std::fprintf(stderr,
                         "  steps %llu-%llu: support %llu, not growing %llu (largest snapshot value among them %llu), "
                         "max %llu, clamped so far %llu, %.1f s\n",
                         ull(c.stepsRun - kBlock), ull(c.stepsRun), ull(support), ull(stalled), ull(largestStalled),
                         ull(top), ull(c.clamped), secondsSince(t0));
        }
        if (grew) {
            c.accepted = true;
            c.snapshotStep = c.stepsRun - kBlock;
            c.compareStep = c.stepsRun;
            c.support = support;
            c.margin = margin;
            for (i64 i = 0; i < m; ++i) {
                if (snap[i] == 0) continue;
                if (c.ratioDen == 0 ||
                    static_cast<u128>(cur[i]) * c.ratioDen < static_cast<u128>(c.ratioNum) * snap[i]) {
                    c.ratioNum = cur[i];
                    c.ratioDen = snap[i];
                }
            }
            if (keep != nullptr) {
                keep->v = snap;
                keep->w = cur;
            }
            break;
        }
        if (top == 0) {  // every later snapshot is zero, because F(0) = 0
            c.died = true;
            break;
        }
        snap.swap(cur);
    }
    return c;
}

long double columnBound(u64 num, u64 den, const ColumnCertificate& c) {
    const long double ratio = static_cast<long double>(c.ratioNum) / static_cast<long double>(c.ratioDen);
    return static_cast<long double>(num) / static_cast<long double>(den) * std::pow(ratio, 1.0L / kBlock);
}

struct ColumnRun {
    u64 states = 0;
    u64 edges = 0;
    ColumnCertificate cert;
};

ColumnRun runColumn(const Params& p, u64 num, u64 den, u64 scans, int scaleBits, bool verbose,
                    BlockVectors* keep = nullptr) {
    const auto t0 = std::chrono::steady_clock::now();
    const Automaton g = enumerate(p, verbose);
    ColumnRun r;
    r.states = g.size();
    for (u32 j : g.succ)
        if (j != kReject) ++r.edges;
    if (verbose) {
        const double gib = (9.0 + 24.0) * static_cast<double>(g.size()) / static_cast<double>(u64{1} << 30);
        std::printf("accessible states: %llu, edges %llu, DP memory about %.2f GiB (%.1f s)\n", ull(r.states),
                    ull(r.edges), gib, secondsSince(t0));
        std::fflush(stdout);
    }
    r.cert = certifyColumn(g, num, den, scans, scaleBits, verbose, keep);
    if (verbose) {
        std::printf("column dynamic programming: %llu steps, %llu clamped values (%.1f s total)\n",
                    ull(r.cert.stepsRun), ull(r.cert.clamped), secondsSince(t0));
    }
    return r;
}

struct ColumnArgs {
    Params p;
    u64 num = 0, den = 0, scans = 0;
    int scaleBits = kDefaultScaleBits;
};

// The command line after the program name: a b w sites parts num den scans
// [scale-bits]. Returns "" and fills `out`, or returns the error message.
// main() and the high-scale controls both parse through here.
std::string parseColumnArgs(const std::vector<std::string>& args, ColumnArgs& out) {
    out = ColumnArgs{};
    if (args.size() != 8 && args.size() != 9) return "need 8 arguments and an optional scale-bits";
    u64 v[9] = {};
    for (std::size_t k = 0; k < args.size(); ++k) {
        if (!parseU64(args[k].c_str(), v[k]) || (k < 5 && v[k] > 64))
            return "argument " + std::to_string(k + 1) + " (" + args[k] + ") is out of range";
    }
    out.p.a = static_cast<int>(v[0]);
    out.p.b = static_cast<int>(v[1]);
    out.p.w = static_cast<int>(v[2]);
    out.p.sites = static_cast<int>(v[3]);
    out.p.parts = static_cast<int>(v[4]);
    out.num = v[5];
    out.den = v[6];
    out.scans = v[7];
    if (const char* problem = validate(out.p, out.num, out.den, out.scans)) return problem;
    if (out.num > kMaxRational || out.den > kMaxRational) return "need 1 <= num, den <= 10^6";
    if (args.size() == 9) {
        if (v[8] < static_cast<u64>(kMinScaleBits) || v[8] > static_cast<u64>(kMaxScaleBits))
            return "need " + std::to_string(kMinScaleBits) + " <= scale-bits <= " + std::to_string(kMaxScaleBits);
        out.scaleBits = static_cast<int>(v[8]);
    }
    return "";
}

// ---------------------------------------------------------------------------
// Column controls
// ---------------------------------------------------------------------------

// Exact recheck of an accepted block in 128-bit integers:
// X = num^16 T(z0)^16 v by X <- num X_e + den X_o per step. Returns 1 when
// X_i > num^16 v_i on the support of v != 0 and X_i >= num^16 w_i
// everywhere, 0 when either fails, -1 when (num + den)^16 max v would not
// fit in 128 bits.
int exactRecheck(const Automaton& g, u64 num, u64 den, const std::vector<u64>& v, const std::vector<u64>& w) {
    const u128 limit = ~u128{0};
    const u64 top = *std::max_element(v.begin(), v.end());
    if (top == 0) return 0;
    u128 bound = top, scale = 1;
    for (int k = 0; k < kBlock; ++k) {
        if (bound > limit / (num + den)) return -1;
        bound *= num + den;
        scale *= num;
    }
    const u64 n = g.size();
    std::vector<u128> x(v.begin(), v.end()), y(n, 0);
    for (int k = 0; k < kBlock; ++k) {
        for (u64 i = 0; i < n; ++i) {
            const u32 e = g.succ[2 * i], o = g.succ[2 * i + 1];
            y[i] = (e != kReject ? num * x[e] : 0) + (o != kReject ? den * x[o] : 0);
        }
        x.swap(y);
    }
    for (u64 i = 0; i < n; ++i) {
        if (x[i] / scale < w[i]) return 0;               // w <= T^16 v
        if (v[i] > 0 && x[i] <= scale * v[i]) return 0;  // T^16 v > v on the support
    }
    return 1;
}

int runColumnControls() {
    int failures = 0;
    auto check = [&](bool ok, const std::string& what) {
        std::printf("%s  %s\n", ok ? "PASS" : "FAIL", what.c_str());
        std::fflush(stdout);
        if (!ok) ++failures;
    };

    // The production step against a second floor formula, at the extremes
    // of the input ranges, for the default cap and for the largest one.
    {
        std::mt19937_64 rng(2718281828);
        std::vector<std::pair<u64, u64>> rationals = {
            {1, kMaxRational}, {kMaxRational, 1}, {kMaxRational, kMaxRational}, {kMaxRational - 1, kMaxRational},
            {kMaxRational, kMaxRational - 1}, {3, 1}, {7, 3}, {1, 1}};
        for (int r = 0; r < 24; ++r) rationals.push_back({1 + rng() % kMaxRational, 1 + rng() % kMaxRational});
        for (const int bits : {kDefaultScaleBits, kMaxScaleBits}) {
            const u64 cap = scaleCap(bits);
            u64 compared = 0, wrong = 0;
            for (const Params& p : {Params{2, 3, 5, 5, 3}, Params{3, 5, 7, 7, 4}}) {
                const Automaton g = enumerate(p, false);
                const u64 n = g.size();
                std::vector<std::vector<u64>> inputs(4, std::vector<u64>(n, 0));
                for (u64 i = 0; i < n; ++i) {
                    inputs[0][i] = cap;
                    inputs[1][i] = rng() % (cap + 1);
                    inputs[2][i] = rng() % 4;
                    inputs[3][i] = cap - rng() % 3;
                }
                std::vector<u64> out(n, 0);
                for (const auto& [num, den] : rationals) {
                    for (const auto& x : inputs) {
                        columnStep(g, x, out, num, den, cap);
                        for (u64 i = 0; i < n; ++i) {
                            const u32 e = g.succ[2 * i], o = g.succ[2 * i + 1];
                            const u64 xe = e != kReject ? x[e] : 0, xo = o != kReject ? x[o] : 0;
                            // floor(den xo / num) = den q + floor(den r / num) for xo = q num + r,
                            // in 128 bits because den q reaches 10^6 * 2^59.
                            const u128 floored =
                                static_cast<u128>(den) * (xo / num) + static_cast<u128>(den) * (xo % num) / num;
                            const u64 expected = static_cast<u64>(std::min<u128>(cap, xe + floored));
                            const u128 exact = static_cast<u128>(num) * xe + static_cast<u128>(den) * xo;  // num (T x)_i
                            const bool below = static_cast<u128>(num) * out[i] <= exact;
                            const bool tight = out[i] == cap || static_cast<u128>(num) * (out[i] + 1) > exact;
                            ++compared;
                            if (out[i] != expected || !below || !tight) ++wrong;
                        }
                    }
                }
            }
            const std::string capText = "2^" + std::to_string(bits + kCapShift);
            check(wrong == 0, "column step: " + std::to_string(compared) + " values equal min(" + capText +
                                  ", x_e + floor(den x_o / num)) by a second formula, never exceed "
                                  "(T x)_i, and lose less than 1 unless clamped (num, den up to 10^6, entries up to " +
                                  capText + ")");
        }
    }

    // The production step reproduces brute-force root-to-root counts: from
    // e_root, F^s(x)_root = sum_n count[s][n] z^(n-1) exactly when z = 2 or
    // z = 1/2 with the start scaled by 2^L, because every value is then an
    // integer below 2^43.
    {
        const std::vector<Params> small = {
            {1, 2, 3, 3, 1}, {1, 2, 3, 2, 1}, {1, 3, 4, 4, 2}, {1, 3, 4, 3, 2}, {2, 3, 5, 5, 3}, {2, 3, 5, 3, 2},
            {1, 2, 5, 5, 2}, {1, 4, 5, 4, 3}, {2, 4, 6, 6, 3}, {2, 5, 7, 5, 3}, {3, 5, 7, 7, 4}, {1, 3, 7, 4, 2},
        };
        const int L = 18;
        for (const Params& p : small) {
            const Automaton g = enumerate(p, false);
            LiftStats lift;
            u64 lemmaViolations = 0;
            const Counts brute = bruteCounts(p, L, lift, lemmaViolations);
            bool ok = true;
            u64 nonzero = 0;
            for (const auto& [num, den] : {std::pair<u64, u64>{1, 2}, std::pair<u64, u64>{2, 1}}) {
                std::vector<u64> x(g.size(), 0), y(g.size(), 0);
                x[0] = num == 1 ? 1 : u64{1} << L;
                for (int s = 0; s <= L; ++s) {
                    if (s > 0) {
                        if (columnStep(g, x, y, num, den, kCap) != 0) ok = false;
                        x.swap(y);
                    }
                    u64 expected = 0;
                    for (int n = 1; n <= s + 1; ++n)
                        expected += brute[s][n] * (num == 1 ? u64{1} << (n - 1) : u64{1} << (L - (n - 1)));
                    if (x[0] != expected) ok = false;
                    if (expected != 0) ++nonzero;
                }
            }
            check(ok && nonzero > 2, paramsTag(p) +
                                         ": column step from e_root reproduces brute-force root-to-root counts "
                                         "weighted by z = 2 and z = 1/2 up to length " +
                                         std::to_string(L));
        }
    }

    // Certificates by the column test. Animals of G(1,2,3) are the sets with
    // gaps <= 3, so T(1/3) has spectral radius exactly 1: nothing at or above
    // 3 may be certified, and every explicit bound must stay <= 3.
    struct Claim {
        Params p;
        u64 num, den, scans;
        bool expect;
        bool recheck;  // recheck the accepted block in exact 128-bit arithmetic
        const char* why;
    };
    const std::vector<Claim> claims = {
        {{1, 2, 3, 3, 1}, 29, 10, 4096, true, true, "below the exact growth constant 3"},
        {{1, 2, 3, 3, 1}, 2999, 1000, 4096, true, false, "just below the exact growth constant 3"},
        {{1, 2, 3, 3, 1}, 3, 1, 4096, false, false, "the exact critical point"},
        {{1, 2, 3, 3, 1}, 3001, 1000, 4096, false, false, "false target just above 3"},
        {{1, 2, 3, 3, 1}, 31, 10, 4096, false, false, "false target above 3"},
        {{1, 2, 3, 3, 1}, 1000, 1, 1024, false, false, "huge"},
        {{1, 3, 5, 5, 3}, 2, 1, 4096, true, true, "gap sets with gaps in {1,3,5} alone grow like 3"},
        {{1, 3, 5, 5, 3}, 17, 1, 2048, false, false, "above 6e, which bounds animal growth at degree 6"},
        {{2, 3, 7, 6, 3}, 100, 1, 1024, false, false, "huge"},
    };
    for (const Claim& c : claims) {
        BlockVectors kept;
        const ColumnRun r = runColumn(c.p, c.num, c.den, c.scans, kDefaultScaleBits, false, &kept);
        const ColumnCertificate& k = r.cert;
        bool ok = k.accepted == c.expect;
        std::string what = paramsTag(c.p) + ": lambda > " + std::to_string(c.num) + "/" + std::to_string(c.den) +
                           " (" + c.why + ") is " + (c.expect ? "certified" : "not certified");
        if (k.accepted) {
            const long double bound = columnBound(c.num, c.den, k);
            what += " at steps " + std::to_string(k.snapshotStep) + "-" + std::to_string(k.compareStep) +
                    ", margin " + std::to_string(k.margin) + ", explicit bound " +
                    std::to_string(static_cast<double>(bound));
            if (c.p.a == 1 && c.p.b == 2 && c.p.w == 3) ok = ok && bound <= 3.0L + 1e-12L;
            if (c.recheck) {
                const Automaton g = enumerate(c.p, false);
                const int exact = exactRecheck(g, c.num, c.den, kept.v, kept.w);
                ok = ok && exact == 1;
                what += exact == 1 ? ", exact 128-bit recheck T^16 v > v holds"
                                   : (exact < 0 ? ", exact recheck would overflow" : ", exact recheck FAILED");
            }
        } else {
            if (k.died) what += " (vector vanished)";
        }
        check(ok, what);
    }

    // The optional scale-bits argument, through the path main() takes:
    // parseColumnArgs on the command-line words, then runColumn.
    {
        const std::vector<std::string> base = {"1", "2", "3", "3", "1", "3", "1", "4096"};
        auto with = [&](const char* bits) {
            std::vector<std::string> args = base;
            args.push_back(bits);
            return args;
        };
        ColumnArgs a;
        const bool omitted = parseColumnArgs(base, a).empty() && a.scaleBits == kDefaultScaleBits;
        const bool lowest = parseColumnArgs(with("38"), a).empty() && a.scaleBits == 38;
        const bool highest = parseColumnArgs(with("54"), a).empty() && a.scaleBits == 54;
        const bool below = !parseColumnArgs(with("37"), a).empty();
        const bool above = !parseColumnArgs(with("55"), a).empty();
        check(omitted && lowest && highest && below && above,
              "command line: scale-bits defaults to 38, accepts 38 and 54, rejects 37 and 55");
    }
    struct ScaledClaim {
        std::vector<std::string> args;  // the command line after the program name
        bool expect;
        const char* why;
    };
    const std::vector<ScaledClaim> scaledClaims = {
        {{"1", "2", "3", "3", "1", "2999", "1000", "4096", "54"}, true, "just below the exact growth constant 3"},
        {{"1", "2", "3", "3", "1", "3", "1", "4096", "54"}, false, "the exact critical point"},
        {{"1", "2", "3", "3", "1", "3001", "1000", "4096", "54"}, false, "false target just above 3"},
    };
    for (const ScaledClaim& c : scaledClaims) {
        ColumnArgs a;
        const std::string problem = parseColumnArgs(c.args, a);
        if (!problem.empty()) {
            check(false, "scale-bits control: " + problem);
            continue;
        }
        const ColumnRun r = runColumn(a.p, a.num, a.den, a.scans, a.scaleBits, false);
        const ColumnCertificate& k = r.cert;
        // Entries above the default cap show that the larger scale is in effect.
        bool ok = k.accepted == c.expect && k.lastMax > kCap;
        std::string what = paramsTag(a.p) + ", scale-bits " + std::to_string(a.scaleBits) + ": lambda > " +
                           std::to_string(a.num) + "/" + std::to_string(a.den) + " (" + c.why + ") is " +
                           (c.expect ? "certified" : "not certified") + ", last max value " +
                           std::to_string(k.lastMax) + " (default cap 2^43)";
        if (k.accepted) {
            const long double bound = columnBound(a.num, a.den, k);
            what += " at steps " + std::to_string(k.snapshotStep) + "-" + std::to_string(k.compareStep) +
                    ", margin " + std::to_string(k.margin) + ", explicit bound " +
                    std::to_string(static_cast<double>(bound));
            ok = ok && bound <= 3.0L + 1e-12L;
        } else if (k.died) {
            what += " (vector vanished)";
        }
        check(ok, what);
    }

    if (failures == 0)
        std::printf("ALL COLUMN CONTROLS PASSED\n");
    else
        std::printf("%d COLUMN CONTROLS FAILED\n", failures);
    return failures;
}

int runAllControls() {
    std::printf("== graph construction and forward test (controls of independent.cpp) ==\n");
    std::fflush(stdout);
    const int forward = runControls();
    std::printf("== column test ==\n");
    std::fflush(stdout);
    const int column = runColumnControls();
    const bool ok = forward == 0 && column == 0;
    std::printf("%s\n", ok ? "ALL FORWARD AND COLUMN CONTROLS PASSED" : "CONTROLS FAILED");
    return ok ? 0 : 3;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--controls") return runAllControls();
    if (argc != 9 && argc != 10) {
        std::fprintf(stderr,
                     "usage: %s a b w sites parts num den scans [scale-bits]\n"
                     "       %s --controls\n"
                     "Certifies lambda(cubic site animals) > num/den at z = den/num (1 <= num, den <= 10^6) when\n"
                     "the column vector T(z)^t e_root of G(a,b,w) with window limits `sites` and `parts`\n"
                     "grows strictly on its whole support over some 16-step block within `scans` steps.\n"
                     "The column starts at 2^s on the root and is capped at 2^(s+5), s = scale-bits\n"
                     "(38 <= s <= 54, default 38).\n",
                     argv[0], argv[0]);
        return 2;
    }
    ColumnArgs args;
    if (const std::string problem = parseColumnArgs(std::vector<std::string>(argv + 1, argv + argc), args);
        !problem.empty()) {
        std::fprintf(stderr, "error: %s\n", problem.c_str());
        return 2;
    }
    const Params& p = args.p;
    const u64 num = args.num, den = args.den, scans = args.scans;
    const int scaleBits = args.scaleBits;

    std::printf("column: %s, z = den/num = %llu/%llu, scans %llu, scale-bits %d (start 2^%d, cap 2^%d)\n",
                paramsTag(p).c_str(), ull(den), ull(num), ull(scans), scaleBits, scaleBits, scaleBits + kCapShift);
#ifdef _OPENMP
    std::printf("threads: %d\n", omp_get_max_threads());
#endif
    if (den >= num) std::printf("note: num/den <= 1, so the claim is trivial\n");
    std::fflush(stdout);

    const ColumnRun r = runColumn(p, num, den, scans, scaleBits, true);
    const ColumnCertificate& c = r.cert;
    if (c.accepted) {
        std::printf("ACCEPTED: the column vector at step %llu has %llu positive coordinates, and all of them grew\n"
                    "  strictly by step %llu; integer margin min(w_i - v_i) = %llu; smallest ratio\n"
                    "  min w_i / v_i = %llu/%llu = %.12Lf (exact minimum by 128-bit cross multiplication)\n",
                    ull(c.snapshotStep), ull(c.support), ull(c.compareStep), ull(c.margin), ull(c.ratioNum),
                    ull(c.ratioDen), static_cast<long double>(c.ratioNum) / static_cast<long double>(c.ratioDen));
        std::printf("  => lambda(cubic site animals) > %llu/%llu = %.12Lf (strict)\n", ull(num), ull(den),
                    static_cast<long double>(num) / static_cast<long double>(den));
        std::printf("  explicit form lambda >= (num/den) * ratio^(1/16) ~= %.12Lf (floating-point evaluation)\n",
                    columnBound(num, den, c));
    } else {
        std::printf("NOT ACCEPTED within %llu steps%s; this does not refute the bound\n", ull(c.stepsRun),
                    c.died ? " (the vector vanished)" : "");
        std::printf("  last block: %llu of %llu positive coordinates did not grow; the largest of their snapshot "
                    "values is %llu (2^%d = %llu is the cap); max value %llu\n",
                    ull(c.lastStalled), ull(c.lastSupport), ull(c.lastLargestStalled), scaleBits + kCapShift,
                    ull(scaleCap(scaleBits)), ull(c.lastMax));
    }
    std::printf("RESULT accepted=%d a=%d b=%d w=%d sites=%d parts=%d num=%llu den=%llu scans=%llu states=%llu "
                "edges=%llu steps=%llu snapshot=%llu compare=%llu support=%llu margin=%llu ratio=%llu/%llu "
                "clamped=%llu scale_bits=%d\n",
                c.accepted ? 1 : 0, p.a, p.b, p.w, p.sites, p.parts, ull(num), ull(den), ull(scans), ull(r.states),
                ull(r.edges), ull(c.stepsRun), ull(c.snapshotStep), ull(c.compareStep), ull(c.support),
                ull(c.margin), ull(c.ratioNum), ull(c.ratioDen), ull(c.clamped), scaleBits);
    return c.accepted ? 0 : 1;
}
