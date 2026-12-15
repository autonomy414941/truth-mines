#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

#include "cadical.hpp"

using Clock = std::chrono::steady_clock;
using ClauseKey = std::uint64_t;
constexpr int max_order = 22;
constexpr int max_preload = 6;
constexpr int id_bits = 8;
constexpr unsigned id_mask = (1u << id_bits) - 1;
using Edges = std::vector<int>;
using ChordMask = std::array<bool, 1u << id_bits>;

struct Cycle {
    int order;
    std::vector<std::pair<int, int>> chords;
    int id[max_order][max_order]{};

    explicit Cycle(int n) : order(n) {
        for (int a = 0; a < order; ++a)
            for (int b = a + 1; b < order; ++b)
                if (b != a + 1 && b - a != order - 1) {
                    chords.emplace_back(a, b);
                    id[a][b] = id[b][a] = static_cast<int>(chords.size());
                }
    }

    int next(int v) const { return (v + 1) % order; }

    template <class Emit>
    void regularity(Emit emit) const {
        for (int v = 0; v < order; ++v) {
            Edges incident;
            for (int u = 0; u < order; ++u)
                if (id[v][u] != 0)
                    incident.push_back(id[v][u]);
            for (std::size_t a = 0; a < incident.size(); ++a) {
                Edges at_least_two = incident;
                at_least_two.erase(at_least_two.begin() + a);
                emit(at_least_two);
                for (std::size_t b = a + 1; b < incident.size(); ++b)
                    for (std::size_t c = b + 1; c < incident.size(); ++c)
                        emit(Edges{-incident[a], -incident[b], -incident[c]});
            }
        }
    }

    Edges symmetric_support(const Edges& support, int direction, int offset) const {
        Edges result;
        for (int e : support) {
            const auto [a, b] = chords.at(e - 1);
            result.push_back(id[(direction * a + offset + order) % order]
                               [(direction * b + offset + order) % order]);
        }
        std::sort(result.begin(), result.end());
        return result;
    }
};

using Endpoints = std::array<int, 2 * max_preload>;
using Patterns = std::vector<Endpoints>;

Patterns segment_patterns(int k) {
    std::vector<int> segments(k);
    std::iota(segments.begin(), segments.end(), 0);
    Patterns result;
    do {
        // Keep segment zero forward to choose an orientation of the alternate cycle.
        for (int reversed = 0; reversed < (1 << k); reversed += 2) {
            Endpoints joins{};
            for (int i = 0; i < k; ++i) {
                const int a = segments[i];
                const int b = segments[(i + 1) % k];
                joins[2 * i] = 2 * a + 1 - ((reversed >> a) & 1);
                joins[2 * i + 1] = 2 * b + ((reversed >> b) & 1);
            }
            result.push_back(joins);
        }
    } while (std::next_permutation(segments.begin() + 1, segments.end()));
    return result;
}

bool has_shorter_clause(const std::array<int, max_preload>& ids, int length,
                        const std::unordered_set<ClauseKey>& shorter) {
    for (unsigned subset = 3; subset + 1 < (1u << length); ++subset) {
        if (std::popcount(subset) < 2)
            continue;
        ClauseKey key = 0;
        for (int i = 0; i < length; ++i)
            if ((subset >> i) & 1)
                key = (key << id_bits) | ids[i];
        if (shorter.contains(key))
            return true;
    }
    return false;
}

std::vector<ClauseKey> short_exchanges(const Cycle& cycle, int bound,
                                      const ChordMask& forbidden_at_six) {
    std::unordered_set<ClauseKey> shorter;
    std::vector<ClauseKey> result;
    for (int k = 2; k <= bound; ++k) {
        const auto patterns = segment_patterns(k);
        std::array<int, max_preload> cuts{};
        std::iota(cuts.begin(), cuts.begin() + k, 0);
        std::unordered_set<ClauseKey> layer;
        while (true) {
            Endpoints points{};
            for (int i = 0; i < k; ++i) {
                points[2 * i] = cycle.next(cuts[i]);
                points[2 * i + 1] = cuts[(i + 1) % k];
            }
            for (const auto& pattern : patterns) {
                std::array<int, max_preload> ids{};
                int i = 0;
                for (; i < k; ++i) {
                    const int a = points[pattern[2 * i]];
                    const int b = points[pattern[2 * i + 1]];
                    const int id = cycle.id[a][b];
                    if (id == 0 || (k == 6 && forbidden_at_six[id]))
                        break;
                    int position = i;
                    while (position > 0 && ids[position - 1] > id) {
                        ids[position] = ids[position - 1];
                        --position;
                    }
                    ids[position] = id;
                }
                if (i != k)
                    continue;
                if (std::adjacent_find(ids.begin(), ids.begin() + k) != ids.begin() + k)
                    continue;
                if (has_shorter_clause(ids, k, shorter))
                    continue;
                ClauseKey key = 0;
                for (int id : std::span(ids.data(), k))
                    key = (key << id_bits) | id;
                layer.insert(key);
            }
            int i = k - 1;
            while (i >= 0 && cuts[i] == cycle.order - k + i)
                --i;
            if (i < 0)
                break;
            ++cuts[i];
            for (int j = i + 1; j < k; ++j)
                cuts[j] = cuts[j - 1] + 1;
        }
        std::cout << "exchange_clauses " << k << ' ' << layer.size() << '\n';
        std::cout.flush();
        result.insert(result.end(), layer.begin(), layer.end());
        if (k < bound)
            shorter.merge(layer);
    }
    std::sort(result.begin(), result.end());
    return result;
}

struct Deadline : CaDiCaL::Terminator {
    Clock::time_point stop;
    explicit Deadline(int seconds) : stop(Clock::now() + std::chrono::seconds(seconds)) {}
    bool terminate() override { return Clock::now() >= stop; }
};

struct WitnessSearch {
    const Cycle& cycle;
    std::array<std::uint32_t, max_order> adjacent{};
    const std::uint32_t full;
    std::vector<int> path{0};

    WitnessSearch(const Cycle& fixed, const Edges& chosen)
        : cycle(fixed), full((std::uint32_t{1} << cycle.order) - 1) {
        auto add = [&](int a, int b) {
            adjacent[a] |= std::uint32_t{1} << b;
            adjacent[b] |= std::uint32_t{1} << a;
        };
        for (int a = 0; a < cycle.order; ++a)
            add(a, cycle.next(a));
        for (int e : chosen) {
            const auto [a, b] = cycle.chords.at(e - 1);
            add(a, b);
        }
    }

    bool find(std::uint32_t visited, int used, int limit) {
        const int last = path.back();
        if (visited == full) {
            const int total = used + (cycle.id[last][0] != 0);
            return (adjacent[last] & 1) && path[1] < last && 0 < total && total <= limit;
        }
        auto options = adjacent[last] & ~visited;
        while (options != 0) {
            const int v = std::countr_zero(options);
            options &= options - 1;
            const int total = used + (cycle.id[last][v] != 0);
            if (total > limit)
                continue;
            path.push_back(v);
            if (find(visited | (std::uint32_t{1} << v), total, limit))
                return true;
            path.pop_back();
        }
        return false;
    }

    Edges support(const Edges& chosen) const {
        Edges result;
        for (int i = 0; i < cycle.order; ++i) {
            const int a = path.at(i);
            const int b = path.at(cycle.next(i));
            const int id = cycle.id[a][b];
            if (id)
                result.push_back(id);
        }
        std::sort(result.begin(), result.end());
        if (result.empty() || !std::includes(chosen.begin(), chosen.end(), result.begin(), result.end()))
            throw std::runtime_error("invalid alternate cycle");
        return result;
    }
};

int main(int argc, char** argv) {
    if (argc < 8) {
        std::cerr << "Usage: exchange_search ORDER PRELOAD ROUNDS SECONDS SEED single|orbit PREFIX"
                  << " [--compatible-six] [CHORD_ID ...]\n";
        return 2;
    }
    const int n = std::stoi(argv[1]);
    const int preload = std::stoi(argv[2]);
    const int rounds = std::stoi(argv[3]);
    const int seconds = std::stoi(argv[4]);
    const int seed = std::stoi(argv[5]);
    const std::string mode = argv[6];
    const std::string prefix = argv[7];
    if (n < 5 || n > max_order || preload < 0 || preload > std::min(n, max_preload) ||
        rounds < 0 || seconds < 1 || seed < 0 || (mode != "single" && mode != "orbit"))
        throw std::runtime_error("invalid search parameters");

    const Cycle cycle(n);
    Edges required;
    const bool compatible_six = argc > 8 && std::string_view(argv[8]) == "--compatible-six";
    for (int i = compatible_six ? 9 : 8; i < argc; ++i) {
        const std::string_view input(argv[i]);
        const char* end = input.data() + input.size();
        int id = 0;
        const auto parsed = std::from_chars(input.data(), end, id);
        if (parsed.ec != std::errc{} || parsed.ptr != end || id < 1 ||
            id > static_cast<int>(cycle.chords.size())) {
            std::cerr << "Invalid required chord ID: " << input << '\n';
            return 2;
        }
        required.push_back(id);
    }
    std::sort(required.begin(), required.end());
    if (std::adjacent_find(required.begin(), required.end()) != required.end()) {
        std::cerr << "Duplicate required chord ID\n";
        return 2;
    }

    ChordMask forbidden_at_six{};
    if (compatible_six) {
        if (preload != 6 || required.empty()) {
            std::cerr << "--compatible-six requires preload six and required chord IDs\n";
            return 2;
        }
        std::array<int, max_order> degree{};
        for (int id : required) {
            const auto [a, b] = cycle.chords[id - 1];
            ++degree[a];
            ++degree[b];
        }
        // A vertex with two required chords cannot take any other chord.
        for (int id = 1; id <= static_cast<int>(cycle.chords.size()); ++id) {
            const auto [a, b] = cycle.chords[id - 1];
            forbidden_at_six[id] = (degree[a] >= 2 || degree[b] >= 2) &&
                                  !std::binary_search(required.begin(), required.end(), id);
        }
    }

    const auto generation_started = Clock::now();
    const auto preloaded = short_exchanges(cycle, preload, forbidden_at_six);
    const std::chrono::duration<double> generation_time = Clock::now() - generation_started;
    std::cout << "preload_seconds " << generation_time.count() << '\n';
    CaDiCaL::Solver solver;
    solver.set("seed", seed);
    solver.set("quiet", 1);
    std::vector<Edges> added;
    auto emit = [&](const Edges& clause) {
        for (int literal : clause)
            solver.add(literal);
        solver.add(0);
    };
    cycle.regularity(emit);
    for (int id : required)
        emit({id});
    auto decode = [](ClauseKey key) {
        Edges clause;
        for (; key != 0; key >>= id_bits)
            clause.push_back(-static_cast<int>(key & id_mask));
        return clause;
    };
    for (auto key : preloaded)
        emit(decode(key));

    std::ofstream witnesses(prefix + ".witnesses");
    if (!witnesses)
        throw std::runtime_error("could not open witness log");
    Deadline deadline(seconds);
    solver.connect_terminator(&deadline);
    std::string outcome = "round-limit";
    std::array<int, max_order + 1> support_sizes{};
    for (int iteration = 0; iteration < rounds; ++iteration) {
        const int status = solver.solve();
        if (status != 10) {
            outcome = status == 20 ? "unsat" : "time-limit";
            break;
        }
        Edges chosen;
        std::array<int, max_order> degrees{};
        for (int i = 1; i <= static_cast<int>(cycle.chords.size()); ++i) {
            if (solver.val(i) > 0) {
                chosen.push_back(i);
                const auto [a, b] = cycle.chords[i - 1];
                ++degrees[a];
                ++degrees[b];
            }
        }
        if (std::any_of(degrees.begin(), degrees.begin() + n, [](int d) { return d != 2; }))
            throw std::runtime_error("invalid regularity model");
        if (!std::includes(chosen.begin(), chosen.end(), required.begin(), required.end()))
            throw std::runtime_error("candidate omits a required chord");
        if (iteration == 0) {
            std::cout << "first_candidate";
            for (int id : chosen)
                std::cout << ' ' << id;
            std::cout << '\n';
        }
        WitnessSearch witness(cycle, chosen);
        if (!witness.find(1, 0, preload + 1) && !witness.find(1, 0, n)) {
            outcome = "unique-candidate";
            for (int id : chosen)
                std::cout << "candidate_chord " << cycle.chords[id - 1].first << ' '
                          << cycle.chords[id - 1].second << '\n';
            break;
        }
        const auto support = witness.support(chosen);
        if (static_cast<int>(support.size()) <= preload)
            throw std::runtime_error("preloaded clause did not exclude its witness");
        ++support_sizes[support.size()];
        for (int v : witness.path)
            witnesses << v << ' ';
        witnesses << '\n';
        std::vector<Edges> images{support};
        if (mode == "orbit") {
            for (int direction : {1, -1})
                for (int offset = 0; offset < n; ++offset)
                    images.push_back(cycle.symmetric_support(support, direction, offset));
            std::sort(images.begin(), images.end());
            images.erase(std::unique(images.begin(), images.end()), images.end());
        }
        for (auto& image : images) {
            for (int& literal : image)
                literal = -literal;
            emit(image);
            added.push_back(std::move(image));
        }
        if (!witnesses || deadline.terminate()) {
            if (!witnesses)
                throw std::runtime_error("could not write witness log");
            outcome = "time-limit";
            break;
        }
    }

    solver.disconnect_terminator();
    witnesses.close();
    if (!witnesses)
        throw std::runtime_error("could not close witness log");

    std::cout << "outcome " << outcome << '\n';
    for (int k = 0; k <= n; ++k)
        if (support_sizes[k] != 0)
            std::cout << "observed_witnesses " << k << ' ' << support_sizes[k] << '\n';
    std::cout << "added_clauses " << added.size() << '\n';

    std::ofstream dimacs(prefix + ".cnf");
    std::size_t regularity_count = 0;
    cycle.regularity([&](const Edges&) { ++regularity_count; });
    dimacs << "p cnf " << cycle.chords.size() << ' '
           << regularity_count + required.size() + preloaded.size() + added.size() << '\n';
    auto write = [&](const Edges& clause) {
        for (int literal : clause)
            dimacs << literal << ' ';
        dimacs << "0\n";
    };
    cycle.regularity(write);
    for (int id : required)
        write({id});
    for (auto key : preloaded)
        write(decode(key));
    for (const auto& clause : added)
        write(clause);
    dimacs.close();
    if (!dimacs)
        throw std::runtime_error("could not write DIMACS");
}
