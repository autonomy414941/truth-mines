// Verify the six-face inequalities sent by verify_layers.py.
// Each 32-bit mask labels the vertices of one facet of Q_6.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

#if defined(__BMI2__)
#include <immintrin.h>
#endif

namespace {
using Mask = std::uint32_t;
using Id = std::uint16_t;
using Int = std::int64_t;
constexpr Id missing = std::numeric_limits<Id>::max();
constexpr int cases = 10;
constexpr int count = 20594;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

template<typename T>
T read() {
    T value;
    require(bool(std::cin >> value), "incomplete extension input");
    return value;
}

Int coefficient() {
    Int w = read<Int>();
    // A six-face sum has 12 terms. Each term has at most 32 vertex
    // contributions of magnitude at most 10 times this coefficient bound.
    constexpr Int limit = 10'000'000'000'000;
    require(-limit <= w && w <= limit, "extension coefficient out of range");
    return w;
}

constexpr Mask bit(int i) { return Mask{1} << i; }

Mask compress(Mask mask, Mask positions) {
#if defined(__BMI2__)
    return _pext_u32(mask, positions);
#else
    Mask out = 0;
    for (Mask b = 1; positions; positions &= positions - 1, b <<= 1)
        if (mask & bit(std::countr_zero(positions))) out |= b;
    return out;
#endif
}

std::array<Mask, 10> section;
std::array<Mask, 32> adjacent;
std::array<Mask, count> masks;

// The lookup index for a directed split consists of a canonical first
// layer and the second layer in the same frame. Register ALL choices of
// distinguished facet and ALL transports to the canonical first layer.
struct Transport {
    std::array<Id, 256> low{}, high{};
    void set(int v, int w) {
        auto& table = v < 8 ? low : high;
        for (int b = 0; b < 256; ++b)
            if (b & (1 << (v % 8))) table[b] |= bit(w);
    }
    Id operator()(Id x) const { return low[x & 255] | high[x >> 8]; }
};

std::array<Id, 65536> base, frame;
std::vector<Transport> group, inverse;
std::vector<std::vector<Id>> classes;

Id orbit(Mask mask) {
    Id x = mask & 65535;
    Id index = base[x];
    require(index != missing, "missing four-face base");
    Id result = classes[index][inverse[frame[x]](mask >> 16)];
    require(result != missing, "missing five-face orbit");
    return result;
}

void make_lookup() {
    for (int v = 0; v < 32; ++v) {
        for (int i = 0; i < 5; ++i) {
            adjacent[v] |= bit(v ^ (1 << i));
            section[2*i + ((v >> i) & 1)] |= bit(v);
        }
    }
    std::array<int, 4> p = {0, 1, 2, 3};
    do {
        for (int flip = 0; flip < 16; ++flip) {
            Transport g, inv;
            for (int v = 0; v < 16; ++v) {
                int w = flip;
                for (int i = 0; i < 4; ++i)
                    if (v & (1 << i)) w ^= 1 << p[i];
                g.set(v, w);
                inv.set(w, v);
            }
            group.push_back(g);
            inverse.push_back(inv);
        }
    } while (std::next_permutation(p.begin(), p.end()));

    base.fill(missing);
    std::vector<std::vector<Id>> transports(65536);
    for (int id = 0; id < count; ++id) {
        for (int j = 0; j < 10; ++j) {
            Id a = compress(masks[id], section[j]);
            Id b = compress(masks[id], section[j ^ 1]);
            if (base[a] == missing) {
                require(classes.size() < 102, "too many four-face orbits");
                Id idx = classes.size();
                classes.emplace_back(65536, missing);
                // The first base seen in each orbit serves as its frame.
                for (Id k = 0; k < group.size(); ++k) {
                    Id image = group[k](a);
                    base[image] = idx;
                    transports[image].push_back(k);
                    frame[image] = k;
                }
            }
            for (Id k : transports[a]) {
                // Transport k maps the chosen representative to a, so
                // invert it when registering the partner b.
                Id& entry = classes[base[a]][inverse[k](b)];
                require(entry == missing || entry == id, "five-face orbit collision");
                entry = id;
            }
        }
    }
    require(classes.size() == 102 && std::count(base.begin(), base.end(), missing) == 65536-14911,
            "four-face coverage");
    for (int id = 0; id < count; ++id)
        require(orbit(masks[id]) == id, "inconsistent five-face lookup");
}

struct Term {
    Int constant, slope0, slope1;
};
struct Facet {
    std::array<Term, cases> terms;
    Int lower = std::numeric_limits<Int>::max();
    bool weighted = false;
};
std::array<Facet, count> facets;
std::array<int, cases> dimension;

void read_weights() {
    for (int& n : dimension) {
        n = read<int>();
        require(9 <= n && n <= 13, "invalid dimension");
    }
    for (int id = 0; id < count; ++id) {
        Mask mask = masks[id] = read<Mask>();
        int d0 = 0, d1 = 0;
        for (Mask x = mask; x; x &= x-1) {
            int v = std::countr_zero(x);
            int d = 0;
            for (int j = 0; j < 5; ++j) d += bool(mask & bit(v ^ (1 << j)));
            require(d <= 2, "invalid base degree");
            d0 += d == 0;
            d1 += d == 1;
        }
        Facet& f = facets[id];
        for (int k = 0; k < cases; ++k) {
            Int h = coefficient(), b0 = coefficient(), b1 = coefficient();
            int r = dimension[k] - 5;
            auto& t = f.terms[k];
            t = {h - 2*d0*b0 - d1*b1, r*b0, r*b1};
            Int low = t.constant + std::min<Int>(0, d0*t.slope0) + std::min<Int>(0, d1*t.slope1);
            f.lower = std::min(f.lower, low);
            f.weighted |= b0 != 0 || b1 != 0;
        }
    }
    std::cin >> std::ws;
    require(std::cin.eof(), "trailing extension input");
}

struct Extensions {
    Id anchor;
    Mask a;
    std::array<Mask, 10> pieces;
    // A disjoint set forest on 64 vertices. Vertices of a are 0..31,
    // vertices in the new layer are 32..63.
    std::array<int, 64> parent;
    std::uint64_t total = 0;

    int root(int v) const {
        while (parent[v] != v) v = parent[v];
        return v;
    }

    void check(Mask b) {
        ++total;
        std::array<Id, 12> ids;
        std::array<Mask, 12> m;
        ids[0] = anchor;
        m[0] = a;
        m[1] = b;
        Int lower = facets[anchor].lower;
        for (int j = 1; j < 12; ++j) {
            if (j >= 2) m[j] = pieces[j-2] | (compress(b, section[j-2]) << 16);
            Id i = ids[j] = orbit(m[j]);
            // Reorienting at a smaller negative facet gives another
            // enumerated extension of exactly the same six-face.
            if (i < anchor && facets[i].lower < 0) return;
            lower += facets[i].lower;
        }
        if (lower >= 0) return;
        std::array<Int, cases> sums{};
        for (int j = 0; j < 12; ++j) {
            const Facet& f = facets[ids[j]];
            int x = 0, y = 0;
            if (f.weighted) {
                for (Mask overlap = m[j] & m[j ^ 1]; overlap; overlap &= overlap-1) {
                    int v = std::countr_zero(overlap);
                    if (adjacent[v] & m[j]) ++y;
                    else ++x;
                }
            }
            for (int k = 0; k < cases; ++k) {
                const auto& t = f.terms[k];
                sums[k] += t.constant + t.slope0*x + t.slope1*y;
            }
        }
        for (Int s : sums) require(s >= 0, "negative six-face sum");
    }

    void extend(Mask b, Mask available, Mask full) {
        check(b);
        while (available) {
            int v = std::countr_zero(available);
            available &= available-1;
            Mask around = b & adjacent[v];
            int d = std::popcount(around) + int(bool(a & bit(v)));
            if (d > 2 || (around & full)) continue;
            Mask next_full = full | (d == 2 ? bit(v) : 0);
            std::array<int, 2> roots{};
            int used = 0;
            if (a & bit(v)) roots[used++] = root(v);
            for (Mask z = around; z; z &= z-1) {
                int u = std::countr_zero(z);
                roots[used++] = root(u + 32);
                if ((a & bit(u)) || (b & adjacent[u])) next_full |= bit(u);
            }
            // Only a new vertex joining two vertices already connected
            // creates a cycle. Otherwise merge their components temporarily.
            if (d == 2 && roots[0] == roots[1]) continue;
            if (d > 0) parent[v+32] = roots[0];
            if (d == 2) parent[roots[1]] = roots[0];
            extend(b | bit(v), available, next_full);
            if (d == 2) parent[roots[1]] = roots[1];
            parent[v+32] = v+32;
        }
    }

    explicit Extensions(Id id) : anchor(id), a(masks[id]) {
        for (int j = 0; j < 10; ++j) pieces[j] = compress(a, section[j]);
        std::iota(parent.begin(), parent.end(), 0);
        Mask available = ~Mask{0};
        for (Mask x = a; x; x &= x-1) {
            int v = std::countr_zero(x);
            Mask around = adjacent[v] & a;
            if (std::popcount(around) == 2) available &= ~bit(v);
            for (Mask z = around & (bit(v)-1); z; z &= z-1) {
                int left = root(v), right = root(std::countr_zero(z));
                require(left != right, "cycle in anchor");
                parent[left] = right;
            }
        }
        extend(0, available, 0);
    }
};
}  // namespace

int main() try {
    read_weights();
    make_lookup();
    std::uint64_t total = 0;
    int anchors = 0;
    for (Id i = 0; i < count; ++i) {
        if (facets[i].lower >= 0) continue;
        ++anchors;
        total += Extensions(i).total;
    }
    std::cout << "Six-face check passed for " << anchors << " anchors and "
              << total << " labeled extensions.\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
