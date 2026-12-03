// independent.cpp
//
// Clean-room transfer-matrix lower bound for the growth constant lambda of
// site animals on the simple cubic lattice (polycubes counted up to
// translation).
//
// Build:  g++ -std=c++20 -O3 -march=native -fopenmp -o independent independent.cpp
// Run:    ./independent a b w sites parts num den scans
//         ./independent --controls
// Exit:   0 certificate found, 1 no certificate within `scans` steps,
//         2 usage or internal error, 3 a control failed.
//
// What an ACCEPTED line proves
// ----------------------------
// G = G(a,b,w) is the graph on Z with edges {x, x+d}, d in {a, b, w},
// 0 < a < b < w <= 31: the image of Z^3 under pi(x,y,z) = a x + b y + w z.
//
// (1) Lift. Let S be finite with min S = 0 and G[S] connected. Put 0 at the
//     origin and walk a spanning tree of G[S], sending each tree edge of
//     difference +-a, +-b, +-w to the unit step +-e1, +-e2, +-e3. The image
//     P(S) is a connected set of cells and pi maps it onto S bijectively, so
//     |P(S)| = |S|. If P(S') is a translate of P(S), then S' is a translate
//     of S, so S' = S because both have minimum 0. Hence a_n is at least the
//     number of connected n-subsets of G with minimum 0.
//
// (2) Scan. The seed 0 is occupied; the integers 1, 2, ... are then read in
//     order, each occupied (weight z) or empty (weight 1). The state after
//     integer i is the window i-w+1..i: which positions are occupied and how
//     the components of G[S n [0,i]] partition them, connections through
//     integers that already left the window included. The earlier neighbours
//     of i+1 are i+1-a, i+1-b, i+1-w, all inside the window, so the new site
//     merges their classes first; only then is the oldest position i+1-w
//     forgotten. If a class becomes empty, that prefix component has no vertex
//     within distance w of any later integer, S can never become connected,
//     and the step is rejected. So every prefix component keeps a window
//     representative and the window partition is exactly the component
//     structure of the prefix. Windows with more than `sites` occupied
//     positions or more than `parts` classes are dropped; that only removes
//     words. Root = "only the newest integer occupied". A root-to-root word
//     of length s is exactly one set S with min 0, max s, S n [s-w+1, s-1]
//     empty and S connected, so coefficientwise
//         A(z) = sum_n a_n z^n  >=  z sum_{s>=0} T(z)^s[root][root],
//     where T(z)[i][j] is z when the step i -> j occupies the new integer and
//     1 when it leaves it empty.
//
// (3) Certificate. Only trim states are kept: accessible (reachable from the
//     root) and co-accessible (the root is reachable from them). Every
//     root-to-root path stays among them, so the diagonal entry is unchanged.
//     At z0 = den/num the program starts from U = 2^38 at the root and
//     iterates v <- v T(z0), rounding every product down and clamping every
//     value down, so each computed vector is entrywise <= the exact one. At
//     each 16-step boundary the vector is rescaled by a power of two (right
//     shifts round down) and kept as the snapshot v. If the vector w computed
//     16 steps later has w_i > v_i for every i with v_i > 0, and v != 0, then
//     v T(z0)^16 >= c v with c = min_{v_i > 0} w_i / v_i > 1.
//
// (4) Strictness. For 0 < z <= z0 every entry of T(z)^16 is a polynomial of
//     degree <= 16 with nonnegative coefficients, so
//     T(z)^16 >= (z/z0)^16 T(z0)^16 entrywise. At z1 = z0 c^{-1/16} this
//     gives v T(z1)^16 >= v, hence v T(z1)^{16k} >= v for every k. Fix i with
//     v_i > 0; for each k some j has T(z1)^{16k}[j][i] >= v_i / |v|_1. A path
//     root -> j (accessibility) and a path i -> root (co-accessibility) have
//     positive weight at z1, and there are finitely many j, so
//     T(z1)^s[root][root] stays above a positive constant for infinitely many
//     s. The series diverges at z1, so 1/lambda <= z1 and
//         lambda >= (num/den) c^{1/16} > num/den.
//     Without accessibility the growing coordinates need not be fed from the
//     root; without co-accessibility their mass need not return to it.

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
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

using u8 = std::uint8_t;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i64 = std::int64_t;
using u128 = unsigned __int128;

constexpr u32 kReject = 0xFFFFFFFFu;
constexpr u64 kMaxStates = (u64{1} << 31) - 1;  // edge counts stay below 2^32

// Overflow budget of the dynamic programming. Values never exceed kCap =
// 2^43. A partial sum is at most kSumCap + kCap < 2^63 before it is clamped
// to kSumCap = 2^62. The weighted value sum * den is formed in 128 bits
// (< 2^62 * 2^62) and divided by num before it is clamped to kCap. Every
// clamp and every division rounds down, so it can only weaken a certificate.
constexpr u64 kStart = u64{1} << 38;   // U: initial value at the root, rescale target
constexpr u64 kCap = u64{1} << 43;
constexpr u64 kSumCap = u64{1} << 62;
constexpr int kBlock = 16;

[[noreturn]] void fail(const char* message) {
    std::fprintf(stderr, "error: %s\n", message);
    std::exit(2);
}

unsigned long long ull(u64 x) { return static_cast<unsigned long long>(x); }

double secondsSince(std::chrono::steady_clock::time_point t0) {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
}

struct Params {
    int a = 0, b = 0, w = 0;  // edge differences, 0 < a < b < w <= 31
    int sites = 0;            // most occupied positions allowed in the window
    int parts = 0;            // most classes allowed in the window
};

std::string paramsTag(const Params& p) {
    return "G(" + std::to_string(p.a) + "," + std::to_string(p.b) + "," + std::to_string(p.w) +
           ") sites=" + std::to_string(p.sites) + " parts=" + std::to_string(p.parts);
}

// ---------------------------------------------------------------------------
// Window state and one scan step
// ---------------------------------------------------------------------------

// The window after scanning integer i. Bit k of a class mask stands for the
// integer i - k (k = 0 newest, k = w - 1 oldest). Classes are disjoint,
// nonempty and sorted by lowest set bit, which makes the form canonical.
struct Window {
    std::array<u32, 32> cls{};
    int n = 0;

    u32 occupancy() const {
        u32 occ = 0;
        for (int i = 0; i < n; ++i) occ |= cls[i];
        return occ;
    }

    bool operator==(const Window& o) const {
        if (n != o.n) return false;
        for (int i = 0; i < n; ++i)
            if (cls[i] != o.cls[i]) return false;
        return true;
    }
};

Window rootWindow() {
    Window s;
    s.cls[0] = 1u;
    s.n = 1;
    return s;
}

// Scans the next integer, occupied or empty. Returns false when the step is
// rejected: a prefix component would lose its last window representative,
// or the window would exceed `sites` or `parts`.
bool step(const Params& p, const Window& s, bool occupied, Window& out) {
    const u32 window = (u32{1} << p.w) - 1;
    const u32 neighbours = (u32{1} << p.a) | (u32{1} << p.b) | (u32{1} << p.w);
    // Every old position moves up by one. The new integer takes bit 0 and the
    // oldest one sits at bit w until it is forgotten below, so the w-edge to
    // the oldest site is made before that site leaves.
    Window t;
    if (occupied) {
        u32 merged = 1u;
        for (int i = 0; i < s.n; ++i) {
            const u32 c = s.cls[i] << 1;
            if (c & neighbours) merged |= c;
        }
        t.cls[t.n++] = merged;  // holds bit 0, so it stays first in order
    }
    for (int i = 0; i < s.n; ++i) {
        const u32 c = s.cls[i] << 1;
        if (occupied && (c & neighbours)) continue;  // already merged
        t.cls[t.n++] = c;
    }
    // Forget the oldest integer. Dropping the top bit keeps the lowest-bit
    // order; an emptied class is a prefix component no later site can reach.
    u32 occ = 0;
    for (int i = 0; i < t.n; ++i) {
        t.cls[i] &= window;
        if (t.cls[i] == 0) return false;
        occ |= t.cls[i];
    }
    if (t.n > p.parts || std::popcount(occ) > p.sites) return false;
    out = t;
    return true;
}

// ---------------------------------------------------------------------------
// Packed key: occupancy word (w bits), then the class label of each occupied
// position in increasing position order. Labels are class indices in
// canonical order, so they form a restricted growth string. At most
// 31 + 31 * 5 = 186 bits.
// ---------------------------------------------------------------------------

struct Key {
    std::array<u64, 3> word{};
    bool operator==(const Key&) const = default;
};

int bitsFor(int count) {  // bits needed for the values 0 .. count-1
    int bits = 0;
    while ((1 << bits) < count) ++bits;
    return bits;
}

class Codec {
public:
    explicit Codec(const Params& p) : w_(p.w), labelBits_(bitsFor(p.parts)) {}

    Key encode(const Window& s) const {
        std::array<u8, 32> label{};
        u32 occ = 0;
        for (int c = 0; c < s.n; ++c) {
            occ |= s.cls[c];
            for (u32 m = s.cls[c]; m != 0; m &= m - 1) label[std::countr_zero(m)] = static_cast<u8>(c);
        }
        Key k;
        int pos = 0;
        put(k, pos, occ, w_);
        for (u32 m = occ; m != 0; m &= m - 1) put(k, pos, label[std::countr_zero(m)], labelBits_);
        return k;
    }

    Window decode(const Key& k) const {
        Window s;
        int pos = 0;
        const u32 occ = static_cast<u32>(get(k, pos, w_));
        for (u32 m = occ; m != 0; m &= m - 1) {
            const int c = static_cast<int>(get(k, pos, labelBits_));
            s.cls[c] |= u32{1} << std::countr_zero(m);
            s.n = std::max(s.n, c + 1);
        }
        return s;
    }

private:
    static void put(Key& k, int& pos, u64 value, int bits) {
        if (bits == 0) return;
        const int idx = pos >> 6, off = pos & 63;
        k.word[idx] |= value << off;
        if (off + bits > 64) k.word[idx + 1] |= value >> (64 - off);
        pos += bits;
    }

    static u64 get(const Key& k, int& pos, int bits) {
        if (bits == 0) return 0;
        const int idx = pos >> 6, off = pos & 63;
        u64 value = k.word[idx] >> off;
        if (off + bits > 64) value |= k.word[idx + 1] << (64 - off);
        pos += bits;
        return value & ((u64{1} << bits) - 1);
    }

    int w_;
    int labelBits_;
};

u64 mix64(u64 x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

u64 hashKey(const Key& k) {
    return mix64(k.word[0] ^ mix64(k.word[1] ^ mix64(k.word[2] + 0x9e3779b97f4a7c15ULL)));
}

// Open addressing with linear probing from key to dense index. Indices are
// handed out in insertion order, which is BFS order during enumeration.
// About 24 bytes per key plus 8 to 16 bytes of slots.
class StateTable {
public:
    StateTable() : slots_(u64{1} << 16, u32{0}) {}

    u64 size() const { return keys_.size(); }
    const Key& key(u64 i) const { return keys_[i]; }
    std::vector<Key> takeKeys() { return std::move(keys_); }

    u32 findOrInsert(const Key& k) {
        if (2 * (keys_.size() + 1) > slots_.size()) rehash(2 * slots_.size());
        const u64 mask = slots_.size() - 1;
        for (u64 h = hashKey(k) & mask;; h = (h + 1) & mask) {
            const u32 slot = slots_[h];
            if (slot == 0) {
                if (keys_.size() >= kMaxStates) fail("more than 2^31 - 1 states");
                keys_.push_back(k);
                slots_[h] = static_cast<u32>(keys_.size());
                return slots_[h] - 1;
            }
            if (keys_[slot - 1] == k) return slot - 1;
        }
    }

private:
    void rehash(u64 capacity) {
        std::vector<u32> fresh(capacity, u32{0});
        const u64 mask = capacity - 1;
        for (u64 i = 0; i < keys_.size(); ++i) {
            u64 h = hashKey(keys_[i]) & mask;
            while (fresh[h] != 0) h = (h + 1) & mask;
            fresh[h] = static_cast<u32>(i + 1);
        }
        slots_.swap(fresh);
    }

    std::vector<Key> keys_;
    std::vector<u32> slots_;  // index + 1, 0 = empty
};

// ---------------------------------------------------------------------------
// Transfer automaton: accessible part, then the trim part
// ---------------------------------------------------------------------------

// States reachable from the root (index 0), in BFS order.
struct Automaton {
    std::vector<u32> succ;           // succ[2i + c]: state after reading c from i, or kReject
    std::vector<u8> newestOccupied;  // 1 when bit 0 of the state's window is occupied
    u64 size() const { return newestOccupied.size(); }
};

Automaton enumerate(const Params& p, bool verbose, std::vector<Key>* keys = nullptr) {
    const auto t0 = std::chrono::steady_clock::now();
    const Codec codec(p);
    StateTable table;
    Automaton g;
    table.findOrInsert(codec.encode(rootWindow()));
    g.newestOccupied.push_back(1);
    for (u64 i = 0; i < table.size(); ++i) {
        const Window s = codec.decode(table.key(i));
        for (int c = 0; c < 2; ++c) {
            Window t;
            u32 j = kReject;
            if (step(p, s, c == 1, t)) {
                j = table.findOrInsert(codec.encode(t));
                if (j == g.newestOccupied.size()) g.newestOccupied.push_back(static_cast<u8>(c));
            }
            g.succ.push_back(j);
        }
        if (verbose && (i + 1) % (u64{1} << 22) == 0) {
            std::fprintf(stderr, "  enumerate: %llu expanded, %llu found, %.1f s\n", ull(i + 1),
                         ull(table.size()), secondsSince(t0));
        }
    }
    if (keys != nullptr) *keys = table.takeKeys();
    return g;
}

// The edge i -c-> j occupies the new integer iff c = 1, and then bit 0 of j
// is occupied. So all edges into j carry one weight, which the DP relies on.
bool weightsConsistent(const Automaton& g) {
    for (u64 e = 0; e < g.succ.size(); ++e) {
        const u32 j = g.succ[e];
        if (j != kReject && g.newestOccupied[j] != (e & 1)) return false;
    }
    return true;
}

// Transposed transfer graph on the trim states. pred[start[j] .. start[j+1])
// are the predecessors of j; every edge into j has weight z if occupied[j]
// and weight 1 otherwise. The root keeps index 0.
struct TrimGraph {
    std::vector<u32> start;
    std::vector<u32> pred;
    std::vector<u8> occupied;
    u64 size() const { return occupied.size(); }
};

TrimGraph trim(const Automaton& g) {
    const u64 n = g.size();
    std::vector<u32> start(n + 1, u32{0});
    for (u32 j : g.succ)
        if (j != kReject) ++start[j + 1];
    for (u64 j = 0; j < n; ++j) start[j + 1] += start[j];
    std::vector<u32> pred(start[n]);
    {
        std::vector<u32> fill(start.begin(), start.end() - 1);
        for (u64 e = 0; e < g.succ.size(); ++e) {
            const u32 j = g.succ[e];
            if (j != kReject) pred[fill[j]++] = static_cast<u32>(e / 2);
        }
    }
    // Co-accessible states: backward search from the root. Every state is
    // accessible by construction, and a root-to-j path only visits states
    // that reach j, so the trim states are also accessible inside the trim
    // graph.
    std::vector<u8> coaccessible(n, u8{0});
    {
        std::vector<u32> queue{0};
        coaccessible[0] = 1;
        for (u64 head = 0; head < queue.size(); ++head) {
            const u32 j = queue[head];
            for (u32 e = start[j]; e < start[j + 1]; ++e) {
                const u32 i = pred[e];
                if (!coaccessible[i]) {
                    coaccessible[i] = 1;
                    queue.push_back(i);
                }
            }
        }
    }
    std::vector<u32> index(n, kReject);
    u32 m = 0;
    for (u64 i = 0; i < n; ++i)
        if (coaccessible[i]) index[i] = m++;
    TrimGraph t;
    t.start.reserve(u64{m} + 1);
    t.occupied.reserve(m);
    t.start.push_back(0);
    for (u64 j = 0; j < n; ++j) {
        if (!coaccessible[j]) continue;
        for (u32 e = start[j]; e < start[j + 1]; ++e) {
            if (index[pred[e]] == kReject) fail("internal: a predecessor of a trim state is not trim");
            t.pred.push_back(index[pred[e]]);
        }
        t.start.push_back(static_cast<u32>(t.pred.size()));
        t.occupied.push_back(g.newestOccupied[j]);
    }
    return t;
}

// ---------------------------------------------------------------------------
// Lower-rounded power iteration and the 16-step growth test
// ---------------------------------------------------------------------------

struct Certificate {
    bool accepted = false;
    bool died = false;           // the computed vector became zero
    u64 stepsRun = 0;
    u64 snapshotStep = 0;        // step at which the accepted snapshot was taken
    u64 support = 0;             // positive coordinates of that snapshot
    u64 ratioNum = 0;            // min over the support of w_i / v_i
    u64 ratioDen = 0;
    i64 scaleLog2 = 0;           // net power of two applied by rescaling
    u64 saturated = 0;           // values clamped to kCap
    u64 lastSupport = 0;         // positive coordinates of the last snapshot
    u64 lastStalled = 0;         // of those, the ones that did not grow
    u64 lastLargestStalled = 0;  // largest snapshot value among them (small = rounding noise)
};

// next = v T(den/num) with every value rounded down; returns how many values
// were clamped to kCap.
u64 transferStep(const TrimGraph& g, const std::vector<u64>& cur, std::vector<u64>& next, u64 num,
                 u64 den) {
    const i64 m = static_cast<i64>(g.size());
    u64 saturated = 0;
#pragma omp parallel for schedule(static) reduction(+ : saturated)
    for (i64 j = 0; j < m; ++j) {
        u64 sum = 0;
        for (u32 e = g.start[j]; e < g.start[j + 1]; ++e) {
            sum += cur[g.pred[e]];
            if (sum > kSumCap) sum = kSumCap;
        }
        u128 value = sum;
        if (g.occupied[j]) value = value * den / num;  // floor
        if (value > kCap) {
            value = kCap;
            ++saturated;
        }
        next[j] = static_cast<u64>(value);
    }
    return saturated;
}

Certificate certify(const TrimGraph& g, u64 num, u64 den, u64 scans, bool verbose) {
    const auto t0 = std::chrono::steady_clock::now();
    const i64 m = static_cast<i64>(g.size());
    std::vector<u64> cur(g.size(), 0), next(g.size(), 0), snap(g.size(), 0);
    cur[0] = kStart;
    Certificate cert;
    while (cert.stepsRun + kBlock <= scans) {
        u64 top = 0;
#pragma omp parallel for schedule(static) reduction(max : top)
        for (i64 i = 0; i < m; ++i) top = std::max(top, cur[i]);
        if (top == 0) {
            cert.died = true;
            break;
        }
        // Rescale by a power of two so that the maximum lies in (U/2, U].
        // Only the direction of the snapshot matters, and right shifts round
        // down. Since the snapshot stays <= U < kCap, a value clamped to kCap
        // during the block still counts as grown, and correctly so.
        int right = 0, left = 0;
        while ((top >> right) > kStart) ++right;
        if (right == 0)
            while ((top << (left + 1)) <= kStart) ++left;
        if (right > 0 || left > 0) {
#pragma omp parallel for schedule(static)
            for (i64 i = 0; i < m; ++i) cur[i] = (cur[i] >> right) << left;
            cert.scaleLog2 += left - right;
        }
        snap = cur;
        for (int k = 0; k < kBlock; ++k) {
            cert.saturated += transferStep(g, cur, next, num, den);
            cur.swap(next);
        }
        cert.stepsRun += kBlock;

        // Every positive coordinate of the snapshot must grow strictly. An
        // empty support would pass vacuously, so it never counts.
        u64 support = 0, stalled = 0, largestStalled = 0;
#pragma omp parallel for schedule(static) reduction(+ : support, stalled) reduction(max : largestStalled)
        for (i64 i = 0; i < m; ++i) {
            if (snap[i] == 0) continue;
            ++support;
            if (cur[i] <= snap[i]) {
                ++stalled;
                largestStalled = std::max(largestStalled, snap[i]);
            }
        }
        cert.lastSupport = support;
        cert.lastStalled = stalled;
        cert.lastLargestStalled = largestStalled;
        const bool grew = support > 0 && stalled == 0;
        if (verbose && (cert.stepsRun % 256 == 0 || grew)) {
            std::fprintf(stderr,
                         "  step %llu: support %llu, not growing %llu (largest snapshot value among them %llu), "
                         "max %llu, scale 2^%lld, %.1f s\n",
                         ull(cert.stepsRun), ull(support), ull(stalled), ull(largestStalled), ull(top),
                         static_cast<long long>(cert.scaleLog2), secondsSince(t0));
        }
        if (grew) {
            cert.accepted = true;
            cert.snapshotStep = cert.stepsRun - kBlock;
            cert.support = support;
            for (i64 i = 0; i < m; ++i) {
                if (snap[i] == 0) continue;
                if (cert.ratioDen == 0 ||
                    static_cast<u128>(cur[i]) * cert.ratioDen < static_cast<u128>(cert.ratioNum) * snap[i]) {
                    cert.ratioNum = cur[i];
                    cert.ratioDen = snap[i];
                }
            }
            break;
        }
    }
    return cert;
}

// lambda >= (num/den) * c^(1/16), evaluated in floating point.
long double explicitBound(u64 num, u64 den, const Certificate& c) {
    const long double ratio = static_cast<long double>(c.ratioNum) / static_cast<long double>(c.ratioDen);
    return static_cast<long double>(num) / static_cast<long double>(den) * std::pow(ratio, 1.0L / kBlock);
}

struct Run {
    u64 accessible = 0;
    u64 trimmed = 0;
    u64 edges = 0;
    Certificate cert;
};

Run run(const Params& p, u64 num, u64 den, u64 scans, bool verbose) {
    const auto t0 = std::chrono::steady_clock::now();
    Run r;
    TrimGraph g;
    {
        const Automaton full = enumerate(p, verbose);
        if (!weightsConsistent(full)) fail("internal: an edge weight disagrees with its target state");
        r.accessible = full.size();
        if (verbose) {
            std::printf("accessible states: %llu (%.1f s)\n", ull(r.accessible), secondsSince(t0));
            std::fflush(stdout);
        }
        g = trim(full);
    }
    r.trimmed = g.size();
    r.edges = g.pred.size();
    if (verbose) {
        const double gib =
            (4.0 * static_cast<double>(g.size() + 1) + 4.0 * static_cast<double>(g.pred.size()) +
             25.0 * static_cast<double>(g.size())) / static_cast<double>(u64{1} << 30);
        std::printf("trim states (accessible and co-accessible): %llu, edges %llu, DP memory about %.2f GiB (%.1f s)\n",
                    ull(r.trimmed), ull(r.edges), gib, secondsSince(t0));
        std::fflush(stdout);
    }
    r.cert = certify(g, num, den, scans, verbose);
    if (verbose) {
        std::printf("dynamic programming: %llu steps, %llu clamped values (%.1f s total)\n",
                    ull(r.cert.stepsRun), ull(r.cert.saturated), secondsSince(t0));
    }
    return r;
}

// ---------------------------------------------------------------------------
// Controls: everything below recomputes from scratch what the automaton
// claims, on small instances.
// ---------------------------------------------------------------------------

u64 lowBits(int k) { return k >= 64 ? ~u64{0} : (u64{1} << k) - 1; }

u64 neighbourhood(const Params& p, u64 x) {
    return (x << p.a) | (x >> p.a) | (x << p.b) | (x >> p.b) | (x << p.w) | (x >> p.w);
}

// Component of the single bit `seed` inside `set` (bit x = integer x).
u64 flood(const Params& p, u64 seed, u64 set) {
    u64 comp = seed;
    for (;;) {
        const u64 grown = comp | (neighbourhood(p, comp) & set);
        if (grown == comp) return comp;
        comp = grown;
    }
}

// The window state after integer i, computed from the whole prefix `set`
// (bits 0..i) by flood fill.
struct DirectState {
    bool ok = false;
    bool lost = false;          // a prefix component has no window vertex
    bool viaForgotten = false;  // a class is connected only through integers left behind
    Window window;
};

DirectState directState(const Params& p, u64 set, int i) {
    DirectState d;
    const u64 win = lowBits(i + 1) & ~lowBits(std::max(0, i - p.w + 1));
    std::vector<u64> comps;
    for (u64 rest = set; rest != 0;) {
        const u64 c = flood(p, rest & (0 - rest), set);
        comps.push_back(c);
        rest &= ~c;
    }
    for (u64 c : comps) {
        if ((c & win) == 0) {
            d.lost = true;
            return d;
        }
    }
    if (std::popcount(set & win) > p.sites || static_cast<int>(comps.size()) > p.parts) return d;
    const u64 inWindow = set & win;
    std::vector<u32> classes;
    for (u64 c : comps) {
        const u64 cw = c & win;
        u32 mask = 0;
        for (u64 m = cw; m != 0; m &= m - 1) mask |= u32{1} << (i - std::countr_zero(m));
        classes.push_back(mask);
        if (flood(p, cw & (0 - cw), inWindow) != cw) d.viaForgotten = true;
    }
    std::sort(classes.begin(), classes.end(),
              [](u32 x, u32 y) { return std::countr_zero(x) < std::countr_zero(y); });
    d.window.n = static_cast<int>(classes.size());
    for (int k = 0; k < d.window.n; ++k) d.window.cls[k] = classes[k];
    d.ok = true;
    return d;
}

bool isCanonical(const Params& p, const Window& s) {
    const u32 window = (u32{1} << p.w) - 1;
    u32 seen = 0;
    for (int i = 0; i < s.n; ++i) {
        const u32 c = s.cls[i];
        if (c == 0 || (c & ~window) != 0 || (c & seen) != 0) return false;
        if (i > 0 && std::countr_zero(c) <= std::countr_zero(s.cls[i - 1])) return false;
        seen |= c;
    }
    for (int i = s.n; i < 32; ++i)
        if (s.cls[i] != 0) return false;
    return s.n >= 1 && s.n <= p.parts && std::popcount(seen) <= p.sites;
}

// Applies a word of '0'/'1' (integers 1, 2, ...) from the root.
bool readWord(const Params& p, const std::string& word, Window& out) {
    Window s = rootWindow();
    for (char ch : word) {
        Window t;
        if (!step(p, s, ch == '1', t)) return false;
        s = t;
    }
    out = s;
    return true;
}

using Counts = std::vector<std::vector<u64>>;  // counts[s][n]: length s, n sites with the seed

Counts emptyCounts(int L) {
    Counts c(L + 1, std::vector<u64>(L + 2, 0));
    c[0][1] = 1;  // the seed alone, s = 0
    return c;
}

struct WalkStats {
    u64 nodes = 0, mismatches = 0, lost = 0, viaForgotten = 0, oldestJoins = 0;
    Counts roots;
};

// Every word up to length L, automaton against direct closure at each step.
void walk(const Params& p, const Codec& codec, int L, int i, u64 set, const Window& s, WalkStats& st) {
    if (i == L) return;
    const int j = i + 1;
    const u32 oldest = u32{1} << (p.w - 1);
    for (int c = 0; c < 2; ++c) {
        const u64 next = c ? (set | (u64{1} << j)) : set;
        Window t;
        const bool ok = step(p, s, c == 1, t);
        const DirectState d = directState(p, next, j);
        ++st.nodes;
        st.lost += d.lost ? 1 : 0;
        if (ok != d.ok || (ok && (!(t == d.window) || !(codec.decode(codec.encode(t)) == t)))) {
            ++st.mismatches;
            continue;
        }
        if (!ok) continue;
        st.viaForgotten += d.viaForgotten ? 1 : 0;
        if (c == 1)
            for (int k = 0; k < s.n; ++k)
                if (s.cls[k] == oldest) ++st.oldestJoins;  // only the w-edge keeps that class alive
        if (t.n == 1 && t.cls[0] == 1u) ++st.roots[j][std::popcount(next)];
        walk(p, codec, L, j, next, t, st);
    }
}

// Window limits at every prefix time 1..s, from scratch. `lost` reports a
// prefix component without a window vertex, which a connected S never has.
bool withinLimits(const Params& p, u64 S, int s, bool& lost) {
    bool ok = true;
    for (int i = 1; i <= s; ++i) {
        const u64 prefix = S & lowBits(i + 1);
        const u64 win = prefix & ~lowBits(std::max(0, i - p.w + 1));
        if (std::popcount(win) > p.sites) ok = false;
        int comps = 0;
        for (u64 rest = prefix; rest != 0; ++comps) {
            const u64 c = flood(p, rest & (0 - rest), prefix);
            if ((c & win) == 0) lost = true;
            rest &= ~c;
        }
        if (comps > p.parts) ok = false;
    }
    return ok;
}

struct LiftStats {
    u64 checked = 0, failures = 0;
    std::set<std::vector<i64>> animals;  // translation classes seen so far
};

// Lifts a BFS spanning tree of G[S] to unit steps in Z^3 and checks that the
// cells are distinct, connected, project back onto S, and that no earlier
// set gave a translate of the same polycube.
void liftCheck(const Params& p, u64 S, LiftStats& st) {
    ++st.checked;
    std::array<std::array<i64, 3>, 64> point{};
    u64 reached = 1;
    std::vector<int> queue{0};
    const int diff[3] = {p.a, p.b, p.w};
    for (std::size_t h = 0; h < queue.size(); ++h) {
        const int x = queue[h];
        for (int axis = 0; axis < 3; ++axis) {
            for (int sign = 1; sign >= -1; sign -= 2) {
                const int y = x + sign * diff[axis];
                if (y < 0 || y > 63 || ((S >> y) & 1) == 0 || ((reached >> y) & 1) != 0) continue;
                point[y] = point[x];
                point[y][axis] += sign;
                reached |= u64{1} << y;
                queue.push_back(y);
            }
        }
    }
    bool ok = reached == S;
    std::vector<std::array<i64, 3>> cells;
    for (u64 m = S; m != 0; m &= m - 1) {
        const int y = std::countr_zero(m);
        const auto& q = point[y];
        if (p.a * q[0] + p.b * q[1] + p.w * q[2] != y) ok = false;
        cells.push_back(q);
    }
    std::sort(cells.begin(), cells.end());
    if (std::adjacent_find(cells.begin(), cells.end()) != cells.end()) ok = false;
    std::vector<char> seen(cells.size(), 0);
    std::vector<std::size_t> stack{0};
    seen[0] = 1;
    std::size_t count = 1;
    while (!stack.empty()) {
        const std::size_t u = stack.back();
        stack.pop_back();
        for (std::size_t v = 0; v < cells.size(); ++v) {
            if (seen[v]) continue;
            const i64 dist = std::llabs(cells[u][0] - cells[v][0]) + std::llabs(cells[u][1] - cells[v][1]) +
                             std::llabs(cells[u][2] - cells[v][2]);
            if (dist == 1) {
                seen[v] = 1;
                ++count;
                stack.push_back(v);
            }
        }
    }
    if (count != cells.size()) ok = false;
    std::vector<i64> canon;
    for (const auto& q : cells)
        for (int k = 0; k < 3; ++k) canon.push_back(q[k] - cells[0][k]);
    if (!st.animals.insert(canon).second) ok = false;
    if (!ok) ++st.failures;
}

// Sets a root-to-root word of length s must produce, counted directly: min 0,
// max s, nothing else in [s-w+1, s-1], G[S] connected, window limits at
// every prefix time.
Counts bruteCounts(const Params& p, int L, LiftStats& lift, u64& lemmaViolations) {
    Counts counts = emptyCounts(L);
    liftCheck(p, 1, lift);
    for (int s = p.w; s <= L; ++s) {  // for 1 <= s < w the seed lies in [s-w+1, s-1]
        const int freeCount = s - p.w;  // free integers 1 .. s-w
        for (u64 m = 0; m < (u64{1} << freeCount); ++m) {
            const u64 S = 1 | (m << 1) | (u64{1} << s);
            if (flood(p, 1, S) != S) continue;
            bool lost = false;
            const bool ok = withinLimits(p, S, s, lost);
            if (lost) ++lemmaViolations;
            if (!ok) continue;
            ++counts[s][std::popcount(S)];
            liftCheck(p, S, lift);
        }
    }
    return counts;
}

// Exact root-to-root counts from the forward automaton.
Counts automatonCounts(const Automaton& g, int L) {
    const u64 n = g.size();
    const int width = L + 2;
    std::vector<u64> cur(n * width, 0), nxt(n * width, 0);
    cur[1] = 1;
    Counts out = emptyCounts(L);
    for (int s = 1; s <= L; ++s) {
        std::fill(nxt.begin(), nxt.end(), u64{0});
        for (u64 i = 0; i < n; ++i) {
            for (int c = 0; c < 2; ++c) {
                const u32 j = g.succ[2 * i + c];
                if (j == kReject) continue;
                for (int k = 0; k + c < width; ++k) nxt[u64{j} * width + k + c] += cur[i * width + k];
            }
        }
        cur.swap(nxt);
        for (int k = 0; k < width; ++k) out[s][k] = cur[k];
    }
    return out;
}

// Exact root-to-root counts from the trimmed, transposed graph the DP uses.
Counts trimCounts(const TrimGraph& g, int L) {
    const u64 n = g.size();
    const int width = L + 2;
    std::vector<u64> cur(n * width, 0), nxt(n * width, 0);
    cur[1] = 1;
    Counts out = emptyCounts(L);
    for (int s = 1; s <= L; ++s) {
        std::fill(nxt.begin(), nxt.end(), u64{0});
        for (u64 j = 0; j < n; ++j) {
            const int c = g.occupied[j];
            for (u32 e = g.start[j]; e < g.start[j + 1]; ++e) {
                const u64 i = g.pred[e];
                for (int k = 0; k + c < width; ++k) nxt[j * width + k + c] += cur[i * width + k];
            }
        }
        cur.swap(nxt);
        for (int k = 0; k < width; ++k) out[s][k] = cur[k];
    }
    return out;
}

// A random canonical window: random occupancy, labels as a random
// restricted growth string with at most `parts` classes.
Window randomWindow(std::mt19937_64& rng, const Params& p) {
    const int target = 1 + static_cast<int>(rng() % static_cast<u64>(p.sites));
    u32 occ = 0;
    while (std::popcount(occ) < target) occ |= u32{1} << (rng() % static_cast<u64>(p.w));
    Window s;
    for (u32 m = occ; m != 0; m &= m - 1) {
        const int label = static_cast<int>(rng() % static_cast<u64>(std::min(s.n + 1, p.parts)));
        s.cls[label] |= u32{1} << std::countr_zero(m);
        s.n = std::max(s.n, label + 1);
    }
    return s;
}

// One random word over integers 1..62; returns the disagreements found.
u64 randomWalk(const Params& p, const Codec& codec, std::mt19937_64& rng, std::bernoulli_distribution& occupy,
               u64& steps) {
    Window s = rootWindow();
    u64 set = 1, mismatches = 0;
    for (int j = 1; j <= 62; ++j) {
        const int first = occupy(rng) ? 1 : 0;
        bool moved = false;
        for (int c : {first, 1 - first}) {
            const u64 next = c ? (set | (u64{1} << j)) : set;
            Window t;
            const bool ok = step(p, s, c == 1, t);
            const DirectState d = directState(p, next, j);
            ++steps;
            if (ok != d.ok || (ok && (!(t == d.window) || !(codec.decode(codec.encode(t)) == t)))) ++mismatches;
            if (ok && d.ok) {
                s = t;
                set = next;
                moved = true;
                break;
            }
        }
        if (!moved) break;
    }
    return mismatches;
}

int runControls() {
    int failures = 0;
    auto check = [&](bool ok, const std::string& what) {
        std::printf("%s  %s\n", ok ? "PASS" : "FAIL", what.c_str());
        std::fflush(stdout);
        if (!ok) ++failures;
    };

    // Named cases.
    {
        Window s;
        const Params p123{1, 2, 3, 3, 1};
        check(readWord(p123, "00", s) && !readWord(p123, "000", s),
              "G(1,2,3): the seed followed by three empty integers is rejected (obsolete component)");
        check(readWord(p123, "001", s) && s == rootWindow(),
              "G(1,2,3): {0,3} returns to the root through the w-edge to the oldest site");
        check(readWord({2, 3, 5, 5, 5}, "01100", s) && s.n == 1 && s.cls[0] == 0b1100u,
              "G(2,3,5): after {0,2,3} and two empty integers, 2 and 3 share a class only through 0");
        check(!readWord({2, 3, 5, 5, 1}, "1", s) && readWord({2, 3, 5, 5, 2}, "1", s) && s.n == 2,
              "G(2,3,5): an isolated new site is a second class and needs parts >= 2");
        check(readWord({1, 2, 3, 2, 1}, "1", s) && !readWord({1, 2, 3, 2, 1}, "11", s),
              "G(1,2,3): a third occupied window site needs sites >= 3");
    }

    // Exhaustive comparisons on small instances.
    const std::vector<Params> small = {
        {1, 2, 3, 3, 1}, {1, 2, 3, 2, 1}, {1, 3, 4, 4, 2}, {1, 3, 4, 3, 2}, {2, 3, 5, 5, 3}, {2, 3, 5, 3, 2},
        {1, 2, 5, 5, 2}, {1, 4, 5, 4, 3}, {2, 4, 6, 6, 3}, {2, 5, 7, 5, 3}, {3, 5, 7, 7, 4}, {1, 3, 7, 4, 2},
    };
    const int L = 18;
    u64 viaForgotten = 0, oldestJoins = 0, lostRejections = 0;
    for (const Params& p : small) {
        const std::string tag = paramsTag(p);
        std::vector<Key> keys;
        const Automaton g = enumerate(p, false, &keys);
        const Codec codec(p);
        bool canonical = keys.size() == g.size();
        for (u64 i = 0; canonical && i < keys.size(); ++i) {
            const Window s = codec.decode(keys[i]);
            if (!isCanonical(p, s) || !(codec.encode(s) == keys[i]) || (s.occupancy() & 1u) != g.newestOccupied[i])
                canonical = false;
        }
        check(canonical && weightsConsistent(g),
              tag + ": " + std::to_string(g.size()) + " states are canonical and edge weights match targets");
        if (p.a == 1 && p.b == 2 && p.w == 3 && p.sites == 3)
            check(g.size() == 7, tag + ": exactly the 7 nonempty occupancy patterns are states");
        const TrimGraph t = trim(g);

        WalkStats ws;
        ws.roots = emptyCounts(L);
        walk(p, codec, L, 0, 1, rootWindow(), ws);
        check(ws.mismatches == 0, tag + ": automaton equals direct closure on " + std::to_string(ws.nodes) +
                                      " word extensions up to length " + std::to_string(L));
        viaForgotten += ws.viaForgotten;
        oldestJoins += ws.oldestJoins;
        lostRejections += ws.lost;

        LiftStats lift;
        u64 lemmaViolations = 0;
        const Counts brute = bruteCounts(p, L, lift, lemmaViolations);
        u64 total = 0;
        for (const auto& row : brute)
            for (u64 x : row) total += x;
        check(brute == ws.roots && brute == automatonCounts(g, L) && brute == trimCounts(t, L),
              tag + ": root-to-root counts (words, automaton, trim graph) equal brute force over " +
                  std::to_string(total) + " sets");
        check(lemmaViolations == 0, tag + ": no connected set ever loses a prefix component");
        check(lift.failures == 0 && lift.checked == total,
              tag + ": " + std::to_string(lift.checked) +
                  " lifts are distinct connected polycubes projecting back to their sets");
    }
    check(viaForgotten > 0, "coverage: " + std::to_string(viaForgotten) +
                                " window classes were connected only through forgotten integers");
    check(oldestJoins > 0, "coverage: " + std::to_string(oldestJoins) +
                               " singleton oldest classes were saved by the new site's w-edge");
    check(lostRejections > 0, "coverage: " + std::to_string(lostRejections) + " steps lost a component");

    // Width 31: codec round trip and random words against direct closure.
    {
        const std::vector<Params> wide = {
            {1, 2, 31, 31, 31}, {5, 17, 31, 9, 4}, {29, 30, 31, 16, 9}, {3, 10, 31, 24, 16}};
        std::mt19937_64 rng(12345);
        bool roundTrip = true;
        for (const Params& p : wide) {
            const Codec codec(p);
            for (int r = 0; r < 100000; ++r) {
                const Window s = randomWindow(rng, p);
                if (!isCanonical(p, s) || !(codec.decode(codec.encode(s)) == s)) roundTrip = false;
            }
        }
        check(roundTrip, "codec: random canonical windows round-trip at width 31 (keys up to 186 bits)");
        u64 steps = 0, mismatches = 0;
        for (const Params& p : wide) {
            const Codec codec(p);
            std::bernoulli_distribution occupy(std::min(0.5, static_cast<double>(p.sites) / p.w));
            for (int r = 0; r < 2000; ++r) mismatches += randomWalk(p, codec, rng, occupy, steps);
        }
        check(mismatches == 0,
              "automaton equals direct closure along " + std::to_string(steps) + " random steps at width 31");
    }

    // Certificates. Animals of G(1,2,3) are the sets with gaps <= 3, so their
    // growth constant is exactly 3 and nothing above 3 may be certified.
    struct Claim {
        Params p;
        u64 num, den, scans;
        bool expect;
        const char* why;
    };
    const std::vector<Claim> claims = {
        {{1, 2, 3, 3, 1}, 29, 10, 4096, true, "below the exact growth constant 3"},
        {{1, 2, 3, 3, 1}, 3, 1, 4096, false, "equal to the exact growth constant 3"},
        {{1, 2, 3, 3, 1}, 31, 10, 4096, false, "above the exact growth constant 3"},
        {{1, 2, 3, 3, 1}, 1000, 1, 1024, false, "huge"},
        {{1, 3, 5, 5, 3}, 2, 1, 4096, true, "gap sets with gaps in {1,3,5} alone grow like 3"},
        {{1, 3, 5, 5, 3}, 17, 1, 2048, false, "above 6e, which bounds animal growth at degree 6"},
        {{2, 3, 7, 6, 3}, 100, 1, 1024, false, "huge"},
    };
    for (const Claim& c : claims) {
        const Run r = run(c.p, c.num, c.den, c.scans, false);
        bool ok = r.cert.accepted == c.expect;
        std::string what = paramsTag(c.p) + ": lambda > " + std::to_string(c.num) + "/" + std::to_string(c.den) +
                           " (" + c.why + ") is " + (c.expect ? "certified" : "not certified");
        if (r.cert.accepted) {
            const long double bound = explicitBound(c.num, c.den, r.cert);
            what += ", explicit bound " + std::to_string(static_cast<double>(bound));
            if (c.p.a == 1 && c.p.b == 2 && c.p.w == 3) ok = ok && bound <= 3.0L + 1e-12L;
        }
        check(ok, what);
    }

    if (failures == 0)
        std::printf("ALL CONTROLS PASSED\n");
    else
        std::printf("%d CONTROLS FAILED\n", failures);
    return failures == 0 ? 0 : 3;
}

bool parseU64(const char* text, u64& out) {
    if (text == nullptr || *text < '0' || *text > '9') return false;
    errno = 0;
    char* end = nullptr;
    const unsigned long long value = std::strtoull(text, &end, 10);
    if (errno != 0 || *end != '\0') return false;
    out = value;
    return true;
}

const char* validate(const Params& p, u64 num, u64 den, u64 scans) {
    if (!(0 < p.a && p.a < p.b && p.b < p.w && p.w <= 31)) return "need 0 < a < b < w <= 31";
    if (p.sites < 1 || p.sites > p.w) return "need 1 <= sites <= w";
    if (p.parts < 1 || p.parts > p.sites) return "need 1 <= parts <= sites";
    if (num == 0 || den == 0 || num > (u64{1} << 62) || den > (u64{1} << 62)) return "need 1 <= num, den <= 2^62";
    if (scans < static_cast<u64>(kBlock)) return "need scans >= 16";
    return nullptr;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--controls") return runControls();
    if (argc != 9) {
        std::fprintf(stderr,
                     "usage: %s a b w sites parts num den scans\n"
                     "       %s --controls\n"
                     "Certifies lambda(cubic site animals) > num/den at z = den/num when the transfer\n"
                     "matrix of G(a,b,w), window limits `sites` and `parts`, shows strict 16-step growth\n"
                     "within `scans` steps.\n",
                     argv[0], argv[0]);
        return 2;
    }
    u64 v[8];
    for (int k = 0; k < 8; ++k) {
        if (!parseU64(argv[k + 1], v[k]) || (k < 5 && v[k] > 64)) {
            std::fprintf(stderr, "error: argument %d (%s) is out of range\n", k + 1, argv[k + 1]);
            return 2;
        }
    }
    Params p;
    p.a = static_cast<int>(v[0]);
    p.b = static_cast<int>(v[1]);
    p.w = static_cast<int>(v[2]);
    p.sites = static_cast<int>(v[3]);
    p.parts = static_cast<int>(v[4]);
    const u64 num = v[5], den = v[6], scans = v[7];
    if (const char* problem = validate(p, num, den, scans)) {
        std::fprintf(stderr, "error: %s\n", problem);
        return 2;
    }

    std::printf("independent: %s, z = den/num = %llu/%llu, scans %llu\n", paramsTag(p).c_str(), ull(den), ull(num),
                ull(scans));
#ifdef _OPENMP
    std::printf("threads: %d\n", omp_get_max_threads());
#endif
    if (den >= num) std::printf("note: num/den <= 1, so the claim is trivial\n");
    std::fflush(stdout);

    const Run r = run(p, num, den, scans, true);
    const Certificate& c = r.cert;
    if (c.accepted) {
        std::printf("ACCEPTED: the snapshot after step %llu has %llu positive coordinates, and all of them grew strictly\n"
                    "  in the next 16 steps; the smallest growth ratio is >= %llu/%llu = %.12Lf\n",
                    ull(c.snapshotStep), ull(c.support), ull(c.ratioNum), ull(c.ratioDen),
                    static_cast<long double>(c.ratioNum) / static_cast<long double>(c.ratioDen));
        std::printf("  => lambda(cubic site animals) > %llu/%llu = %.12Lf (strict)\n", ull(num), ull(den),
                    static_cast<long double>(num) / static_cast<long double>(den));
        std::printf("  explicit form lambda >= (num/den) * ratio^(1/16) ~= %.12Lf (floating-point evaluation)\n",
                    explicitBound(num, den, c));
    } else {
        std::printf("NOT ACCEPTED within %llu steps%s; this does not refute the bound\n", ull(c.stepsRun),
                    c.died ? " (the vector vanished)" : "");
        std::printf("  last block: %llu of %llu positive coordinates did not grow; the largest of their snapshot "
                    "values is %llu\n",
                    ull(c.lastStalled), ull(c.lastSupport), ull(c.lastLargestStalled));
    }
    std::printf("RESULT accepted=%d a=%d b=%d w=%d sites=%d parts=%d num=%llu den=%llu scans=%llu accessible=%llu "
                "trim=%llu edges=%llu steps=%llu snapshot=%llu support=%llu ratio=%llu/%llu clamped=%llu "
                "scale_log2=%lld\n",
                c.accepted ? 1 : 0, p.a, p.b, p.w, p.sites, p.parts, ull(num), ull(den), ull(scans),
                ull(r.accessible), ull(r.trimmed), ull(r.edges), ull(c.stepsRun), ull(c.snapshotStep),
                ull(c.support), ull(c.ratioNum), ull(c.ratioDen), ull(c.saturated),
                static_cast<long long>(c.scaleLog2));
    return c.accepted ? 0 : 1;
}
