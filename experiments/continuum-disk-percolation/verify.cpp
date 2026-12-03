// Exact finite stochastic-domination test for the unit-range Gilbert graph.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = __int128_t;
using Unit = std::int64_t;
constexpr Unit scale = 100000000000000LL;

struct Point {
    int x, y;
};
using Triangle = std::array<Point, 3>;
struct Interval {
    Integer lo = 0, hi = 0;
};

Unit ceil_div(Integer a, Unit b) {
    return static_cast<Unit>((a + b - 1) / b);
}

std::vector<Triangle> mesh(int n) {
    std::vector<Triangle> tris;
    for (int x = 0; x < n; ++x) {
        for (int y = 0; x + y < n; ++y) {
            tris.push_back({Point{x, y}, Point{x + 1, y}, Point{x, y + 1}});
            if (x + y + 1 < n)
                tris.push_back({Point{x + 1, y}, Point{x, y + 1}, Point{x + 1, y + 1}});
        }
    }
    for (int i = 0; i < 5 * n * n; ++i) {
        Triangle copy = tris.at(i);
        for (Point &p : copy)
            p = {-p.y, p.x + p.y};
        tris.push_back(copy);
    }
    return tris;
}

// The side length and intensity are given in thousandths.
std::vector<Interval> void_table(int n, int side, int intensity) {
    constexpr Unit root = 1732050807, denominator = 1000000000;
    static_assert(Integer(root) * root < 3 * Integer(denominator) * denominator);
    Integer x = Integer(scale) * intensity * side * side * root /
                (Integer(4000000000LL) * denominator * n * n);
    if (x <= 0 || x >= scale)
        throw std::invalid_argument("invalid triangle mean");
    Unit z = scale - static_cast<Unit>(x) + ceil_div(x * x, 2 * scale);
    std::vector<Interval> table(6 * n * n + 1);
    table[0] = {scale, scale};
    for (size_t i = 1; i < table.size(); ++i)
        table[i] = {table[i - 1].lo * z / scale, ceil_div(table[i - 1].hi * z, scale)};
    return table;
}

bool bridge(const Triangle &source, const Triangle &child, int n, int limit) {
    for (Point p : source)
        for (Point q : child) {
            int x = q.x + n - p.x, y = q.y + n - p.y;
            if (x * x + x * y + y * y > limit)
                return false;
        }
    return true;
}

struct Geometry {
    int n, count, words;
    std::vector<std::uint64_t> reach;
    std::vector<int> size;
    Geometry(int n, int side)
        : n(n), count(6 * n * n), words((count + 63) / 64), reach(size_t(count) * words),
          size(count) {
        auto triangles = mesh(n);
        // Each oblique coordinate difference has absolute value at most 3n.
        int limit = std::min(27LL * n * n, 1000000LL * n * n / (side * side));
        for (int i = 0; i < count; ++i)
            for (int j = 0; j < count; ++j)
                if (bridge(triangles[i], triangles[j], n, limit)) {
                    reach[size_t(i) * words + j / 64] |= std::uint64_t(1) << (j % 64);
                    ++size[i];
                }
    }
};

// Compress the discrete uniform threshold 1,...,D into intervals with
// identical threshold sets. The last index forces that direction to be ignored.
struct Thresholds {
    std::vector<int> value, multiplicity;
    Thresholds(std::vector<int> bins, int d) {
        bins.push_back(d);
        std::sort(bins.begin(), bins.end());
        int previous = 0;
        for (int b : bins)
            if (b > previous) {
                value.push_back(b);
                multiplicity.push_back(b - previous);
                previous = b;
            }
        value.push_back(d + 1);
        multiplicity.push_back(1);
    }
    int index(int bin) const {
        return std::upper_bound(value.begin(), value.end(), bin) - value.begin();
    }
};

void prefix(std::vector<int> &h, int k) {
    for (int stride : {1, k, k * k})
        for (int i = stride; i < int(h.size()); ++i)
            if ((i / stride) % k)
                h[i] += h[i - stride];
}

// Expand each increasing-event indicator in products of failure indicators.
struct Upset {
    int mask;
    std::array<int, 8> coefficient{};
};
std::vector<Upset> upsets() {
    std::vector<Upset> all;
    for (int u = 1; u < 255; ++u) {
        bool increasing = true;
        for (int s = 0; s < 8; ++s)
            if ((u >> s) & 1)
                for (int r : {1, 2, 4})
                    if (!((u >> (s | r)) & 1))
                        increasing = false;
        if (!increasing)
            continue;
        Upset item{u};
        for (int t = 0; t < 8; ++t)
            for (int s = t;; s = (s - 1) & t) {
                if ((u >> (7 ^ s)) & 1)
                    item.coefficient[t] += std::popcount(unsigned(t ^ s)) % 2 ? -1 : 1;
                if (!s)
                    break;
            }
        all.push_back(item);
    }
    if (all.size() != 18)
        throw std::logic_error("wrong upset count");
    return all;
}

struct Result {
    bool passed;
    int entrance, upset;
    Unit margin; // lower bound for conditional probability slack, in scale units
};

Result test(const Geometry &g, const std::vector<Interval> &voids, int d, bool dump) {
    const int m = g.count, sector = g.n * g.n;
    std::vector<int> bins(m);
    for (int j = 0; j < m; ++j)
        bins[j] = int(d * (scale - voids[g.size[j]].hi) / scale);
    Thresholds levels(bins, d);
    int k = levels.value.size(), volume = k * k * k;
    std::vector<int> atom(m), all(volume);
    for (int j = 0; j < m; ++j) {
        int clockwise = levels.index(bins[(j + sector) % m]);
        int straight = levels.index(bins[j]);
        int counterclockwise = levels.index(bins[(j + m - sector) % m]);
        atom[j] = (clockwise * k + straight) * k + counterclockwise;
        ++all[atom[j]];
    }
    prefix(all, k);
    struct Term {
        int mask;
        Unit weight;
    };
    std::vector<Term> terms;
    for (int a = 0; a < k; ++a)
        for (int b = 0; b < k; ++b)
            for (int c = 0; c < k; ++c) {
                int mask = 0;
                Unit weight = 1;
                for (int w : {a, b, c}) {
                    mask = 2 * mask + int(w != k - 1);
                    weight *= w == k - 1 ? d : levels.multiplicity[w];
                }
                terms.push_back({mask, weight});
            }
    const auto events = upsets();
    Result worst{true, -1, 0, scale};
    std::vector<int> inside(volume);
    for (int i = 0; i < m; ++i) {
        if (!g.size[i])
            throw std::invalid_argument("empty entrance in parameter set");
        std::fill(inside.begin(), inside.end(), 0);
        for (int w = 0; w < g.words; ++w) {
            auto bits = g.reach[size_t(i) * g.words + w];
            while (bits) {
                ++inside[atom[64 * w + std::countr_zero(bits)]];
                bits &= bits - 1;
            }
        }
        prefix(inside, k);
        std::array<Interval, 8> moments{};
        for (int h = 0; h < volume; ++h) {
            const auto a = voids[m - all[h]], b = voids[m - all[h] + inside[h]];
            auto &interval = moments[terms[h].mask];
            interval.lo += terms[h].weight * (a.lo - b.hi);
            interval.hi += terms[h].weight * (a.hi - b.lo);
        }
        for (const auto &event : events) {
            Integer lower = 0, upper = 0;
            for (int t = 0; t < 8; ++t) {
                int coef =
                    8 * event.coefficient[t] - (t == 0 ? std::popcount(unsigned(event.mask)) : 0);
                lower += coef * (coef < 0 ? moments[t].hi : moments[t].lo);
                upper += coef * (coef < 0 ? moments[t].lo : moments[t].hi);
            }
            if (moments[0].lo <= 0)
                throw std::runtime_error("unresolved entrance probability");
            if (dump) {
                // For the six-triangle control D=4, raw moment endpoints fit in 64 bits.
                std::cout << "interval " << i << " " << event.mask << " "
                          << static_cast<Unit>(lower) << " " << static_cast<Unit>(upper) << "\n";
                continue;
            }
            if (upper < 0) {
                // Division truncates toward zero, rounding a negative upper bound upward.
                Unit margin = static_cast<Unit>(upper * scale / (8 * moments[0].hi));
                return {false, i, event.mask, margin};
            }
            if (lower <= 0)
                throw std::runtime_error("unresolved comparison");
            Unit margin = static_cast<Unit>(lower * scale / (8 * moments[0].hi));
            if (margin < worst.margin)
                worst = {true, i, event.mask, margin};
        }
    }
    if (dump)
        return {true, -1, 0, 0};
    if (worst.entrance < 0)
        throw std::logic_error("missing entrance");
    return worst;
}

int main(int argc, char **argv) {
    bool dump = argc == 6 && std::string(argv[5]) == "--intervals";
    if (argc != 5 && !dump) {
        std::cerr << "usage: verify MESH SIDE_THOUSANDTHS INTENSITY_THOUSANDTHS RESOLUTION "
                     "[--intervals]\n";
        return 2;
    }
    int n = std::stoi(argv[1]), a = std::stoi(argv[2]), l = std::stoi(argv[3]),
        d = std::stoi(argv[4]);
    if (n < 1 || n > 100 || a < 1 || a > 500 || l < 1 || l > 10000 || d < 1 || d > 100)
        throw std::invalid_argument("parameters outside verifier range");
    if (dump && (n != 1 || d != 4))
        throw std::invalid_argument("interval dump uses mesh 1 and resolution 4");
    Geometry g(n, a);
    Result result = test(g, void_table(n, a, l), d, dump);
    if (dump)
        return 0;
    std::cout << (result.passed ? "PASS" : "FAIL") << " mesh=" << n << " side=" << a
              << "/1000 intensity=" << l << "/1000 resolution=" << d << " entrances=" << g.count
              << " upsets=18 indexed_entrance=" << result.entrance
              << " indexed_upset=" << result.upset
              << (result.passed ? " conditional_slack_lower=" : " witness_slack_upper=")
              << result.margin << "/" << scale << "\n";
    return result.passed ? 0 : 1;
}
