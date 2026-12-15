#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <charconv>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>

// The bit for the newest scanned site is the least significant bit.
constexpr int slots = 5;
using State = std::array<uint32_t, slots>;
using Row = std::array<uint32_t, 2>;
constexpr uint32_t missing = std::numeric_limits<uint32_t>::max();

// A slot stores an index into states. Equality always compares the full key.
class StateIndex {
    std::vector<uint32_t> buckets = std::vector<uint32_t>(1024, missing);
public:
    std::vector<State> states;
    static size_t hash(const State& state) {
        uint64_t h = 0xcbf29ce484222325ULL;
        for (uint32_t part : state) h = (h ^ part) * 0x9e3779b185ebca87ULL;
        h ^= h >> 33;
        h *= 0xff51afd7ed558ccdULL;
        return h ^ (h >> 33);
    }
    size_t locate(const State& state) const {
        size_t mask = buckets.size() - 1;
        size_t slot = hash(state) & mask;
        while (buckets[slot] != missing && states[buckets[slot]] != state)
            slot = (slot + 1) & mask;
        return slot;
    }
    uint32_t insert(const State& state) {
        if (4 * states.size() >= 3 * buckets.size()) {
            buckets.assign(2 * buckets.size(), missing);
            for (size_t i = 0; i < states.size(); ++i) buckets[locate(states[i])] = i;
        }
        size_t slot = locate(state);
        if (buckets[slot] == missing) {
            if (states.size() >= missing - 1) throw std::length_error("too many states");
            buckets[slot] = states.size();
            states.push_back(state);
        }
        return buckets[slot];
    }
};

struct Window {
    uint32_t mask, neighbors;
    int max_sites, max_parts;

    bool advance(const State& current, bool occupied, State& next) const {
        next = {};
        uint32_t joined = occupied ? 1 : 0;
        int count = 0, sites = occupied;
        for (uint32_t part : current) {
            if (!part) break;
            uint32_t kept = (part << 1) & mask;
            sites += std::popcount(kept);
            if (occupied && (part & neighbors)) {
                joined |= kept;
            } else {
                if (!kept) return false;
                next[count++] = kept;
            }
        }
        if (sites > max_sites || (joined && count >= max_parts)) return false;
        if (joined) next[count++] = joined;
        for (int i = 1; i < count; ++i) {
            uint32_t part = next[i];
            int j = i;
            while (j > 0 && next[j-1] > part) {
                next[j] = next[j-1];
                --j;
            }
            next[j] = part;
        }
        return true;
    }

    std::vector<Row> graph(const State& start) const {
        StateIndex index;
        index.insert(start);
        std::vector<Row> rows;
        for (size_t i = 0; i < index.states.size(); ++i) {
            State current = index.states[i];
            Row row{missing, missing};
            for (int occupied : {0, 1}) {
                State next;
                if (!advance(current, occupied, next)) continue;
                row[occupied] = index.insert(next);
            }
            rows.push_back(row);
        }
        return rows;
    }
};

int argument(std::string_view text) {
    int n;
    auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), n);
    if (error != std::errc{} || end != text.data() + text.size())
        throw std::invalid_argument("expected a decimal integer");
    return n;
}

// This small-graph mode exposes the exact coefficients of the return polynomial.
void print_counts(const std::vector<Row>& rows, int span) {
    using Counts = std::array<uint64_t, 22>;
    std::vector<Counts> current(rows.size()), next(rows.size());
    current[0][1] = 1;
    for (int j = 1; j <= span; ++j) {
        std::fill(next.begin(), next.end(), Counts{});
        for (size_t i = 0; i < rows.size(); ++i) {
            for (int bit : {0, 1}) {
                if (rows[i][bit] == missing) continue;
                for (int n = 1; n <= j; ++n)
                    next[rows[i][bit]][n + bit] += current[i][n];
            }
        }
        current.swap(next);
    }
    for (int n = 1; n <= span + 1; ++n)
        std::cout << n << " " << current[0][n] << '\n';
}

bool certificate(std::vector<Row>& rows, int numerator, int denominator, int scans, int scale_bits) {
    const uint64_t unit = uint64_t{1} << scale_bits;
    const uint64_t cap = unit << 5;
    constexpr int stride = 16;
    std::vector<uint64_t> values(rows.size() + 1), next(values.size()), baseline;
    values[0] = unit;
    for (auto& row : rows)
        for (auto& target : row)
            if (target == missing) target = uint32_t(rows.size());

    for (int step = 1; step <= scans; ++step) {
        if (step % stride == 1) baseline = values;
#ifdef _OPENMP
#pragma omp parallel for schedule(static) if(rows.size() > 1000000)
#endif
        for (size_t i = 0; i < rows.size(); ++i) {
            auto [empty, occupied] = rows[i];
            next[i] = std::min(cap, values[empty] + values[occupied] * denominator / numerator);
        }
        values.swap(next);
        if (values[0] > unit) {
            std::cout << "certified singleton return at scan " << step
                      << " value " << values[0] << " scale " << unit << '\n';
            return true;
        }
        if (step % stride == 0) {
            size_t support = 0;
            uint64_t margin = cap;
            for (size_t i = 0; i < rows.size(); ++i) {
                if (baseline[i] == 0) continue;
                ++support;
                if (values[i] <= baseline[i]) {
                    margin = 0;
                    break;
                }
                margin = std::min(margin, values[i] - baseline[i]);
            }
            if (support && margin) {
                std::cout << "certified scans " << step - stride << " " << step
                          << " support " << support << " minimum integer gain " << margin << '\n';
                // Both factors are at most 2^59, so each cross product fits in 128 bits.
                uint64_t low_num = 0, low_den = 0;
                for (size_t i = 0; i < rows.size(); ++i) {
                    if (baseline[i] == 0) continue;
                    if (!low_den || __uint128_t(values[i]) * low_den < __uint128_t(low_num) * baseline[i]) {
                        low_num = values[i];
                        low_den = baseline[i];
                    }
                }
                std::cout << "minimum ratio " << low_num << "/" << low_den << '\n';
                return true;
            }
        }
    }
    std::cout << "inconclusive; final singleton value " << values[0] << " scale " << unit << '\n';
    return false;
}

int main(int argc, char** argv) try {
    bool counts = argc == 8 && std::string_view(argv[1]) == "--counts";
    if (!counts && argc != 9 && argc != 10) {
        std::cerr << "verify a b w site-cap part-cap numerator denominator scans [scale-bits]\n"
                  << "verify --counts a b w site-cap part-cap span\n";
        return 2;
    }
    int first = counts ? 2 : 1;
    int a = argument(argv[first]), b = argument(argv[first + 1]), w = argument(argv[first + 2]);
    int sites = argument(argv[first + 3]), parts = argument(argv[first + 4]);
    if (!(1 <= a && a < b && b < w && w <= 31 && 1 <= sites && sites <= w &&
          1 <= parts && parts <= slots && parts <= sites)) return 2;
    Window window{(1u << w) - 1, (1u << (a-1)) | (1u << (b-1)) | (1u << (w-1)), sites, parts};
    if (counts) {
        int span = argument(argv[7]);
        if (span < 0 || span > 20) return 2;
        print_counts(window.graph(State{1}), span);
        return 0;
    }
    int numerator = argument(argv[6]), denominator = argument(argv[7]), scans = argument(argv[8]);
    if (!(0 < denominator && denominator < numerator && numerator <= 1000000 &&
          0 < scans && scans <= 1000000)) return 2;
    int scale_bits = argc == 10 ? argument(argv[9]) : 38;
    if (scale_bits < 38 || scale_bits > 54) return 2;
    const uint64_t cap = uint64_t{1} << (scale_bits + 5);
    if (uint64_t(denominator) > std::numeric_limits<uint64_t>::max() / cap) {
        std::cerr << "scale too large for this denominator in 64-bit arithmetic\n";
        return 2;
    }
    auto rows = window.graph(State{1});
    std::cout << "states " << rows.size() << std::endl;
    return certificate(rows, numerator, denominator, scans, scale_bits) ? 0 : 1;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
