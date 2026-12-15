#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;
constexpr int vertices = 8;
constexpr std::array<Edge, 17> core{{{0, 3}, {0, 4}, {0, 5}, {1, 3}, {1, 4}, {1, 5},
                                     {2, 3}, {2, 4}, {2, 5}, {2, 6}, {0, 6}, {1, 6},
                                     {3, 7}, {4, 7}, {5, 7}, {0, 1}, {6, 7}}};
constexpr std::array<Edge, 12> cube{{{0, 1}, {0, 2}, {0, 4}, {1, 3}, {1, 5}, {2, 3},
                                     {2, 6}, {3, 7}, {4, 5}, {4, 6}, {5, 7}, {6, 7}}};

struct Forest {
    std::array<int, vertices> parent;

    Forest() { std::iota(parent.begin(), parent.end(), 0); }

    int root(int vertex) const {
        while (parent[vertex] != vertex) vertex = parent[vertex];
        return vertex;
    }

    bool add(Edge edge) {
        const auto [u, v] = edge;
        int a = root(u), b = root(v);
        if (a == b) return false;
        parent[a] = b;
        return true;
    }
};

template <std::size_t edges>
int path(const std::array<Edge, edges>& graph, unsigned mask, int from, int to, int prev = -1) {
    if (from == to) return 0;
    for (unsigned rest = mask; rest; rest &= rest - 1) {
        const unsigned bit = rest & -rest;
        const auto [u, v] = graph[std::countr_zero(bit)];
        if (u != from && v != from) continue;
        const int next = u == from ? v : u;
        if (next == prev) continue;
        const int tail = path(graph, mask, next, to, from);
        if (tail >= 0) return bit | tail;
    }
    return -1;
}

template <int unmarked>
auto encodings() {
    constexpr int subsets = 1 << unmarked;
    std::array<int, unmarked> powers{};
    powers[0] = 1;
    for (int i = 1; i < unmarked; ++i) powers[i] = 3 * powers[i - 1];
    std::array<int, subsets> code{};
    for (unsigned mask = 1; mask < subsets; ++mask) {
        code[mask] = code[mask & (mask - 1)] + powers[std::countr_zero(mask)];
    }
    return code;
}

using CycleTerms = std::map<int, std::vector<int>>;
using Signs = std::map<int, int>;

struct CrossTerm {
    int first;
    int second;
    std::map<int, int> coefficients;
    int sign = 0;
};

struct IncompatibleSigns : std::runtime_error {
    using std::runtime_error::runtime_error;
};

struct SignedComponents {
    std::vector<int> parent;
    std::vector<int> sign;

    int add() {
        const int index = static_cast<int>(parent.size());
        parent.push_back(index);
        sign.push_back(1);
        return index;
    }

    std::pair<int, int> root(int index) const {
        int product = 1;
        while (parent[index] != index) {
            product *= sign[index];
            index = parent[index];
        }
        return {index, product};
    }

    void join(int first, int second, int product) {
        const auto [a, sign_a] = root(first);
        const auto [b, sign_b] = root(second);
        if (a != b) {
            parent[a] = b;
            sign[a] = sign_a * sign_b * product;
        } else if (sign_a * sign_b != product) {
            throw IncompatibleSigns("Conflicting cycle sign products");
        }
    }
};

template <std::size_t size>
std::vector<Signs> find_signs(const std::vector<CycleTerms>& terms,
                             const std::array<int, size>& code,
                             std::vector<std::int32_t> residual) {
    constexpr int subsets = static_cast<int>(size);
    std::vector<std::int32_t> capacity(residual.size());
    std::vector<CrossTerm> cross_terms;
    SignedComponents components;
    std::vector<Signs> signs(subsets);
    for (int set = 0; set < subsets; ++set) {
        for (const auto& [cycle, monomials] : terms[set]) {
            signs[set].emplace(cycle, components.add());
        }
        const int prefix = code[set];
        for (auto a = terms[set].begin(); a != terms[set].end(); ++a) {
            for (int u : a->second) for (int v : a->second) --residual[prefix + u + v];
            for (auto b = std::next(a); b != terms[set].end(); ++b) {
                CrossTerm cross{signs[set].at(a->first), signs[set].at(b->first), {}};
                for (int u : a->second) for (int v : b->second) {
                    cross.coefficients[prefix + u + v] += 2;
                    capacity[prefix + u + v] += 2;
                }
                cross_terms.push_back(std::move(cross));
            }
        }
    }

    std::size_t remaining = cross_terms.size();
    while (remaining) {
        const auto before = remaining;
        for (auto& cross : cross_terms) {
            if (cross.sign) continue;
            const auto [first, sign_first] = components.root(cross.first);
            const auto [second, sign_second] = components.root(cross.second);
            if (first == second) {
                cross.sign = sign_first * sign_second;
            } else {
                for (const auto& [monomial, coefficient] : cross.coefficients) {
                    const int budget = capacity[monomial] - coefficient;
                    const int target = residual[monomial];
                    const bool positive = std::abs(target - coefficient) <= budget;
                    const bool negative = std::abs(target + coefficient) <= budget;
                    if (!positive && !negative) {
                        throw IncompatibleSigns("Coefficient " + std::to_string(monomial)
                                                + " exceeds its remaining budget");
                    }
                    if (positive && negative) continue;
                    cross.sign = positive ? 1 : -1;
                    components.join(cross.first, cross.second, cross.sign);
                    break;
                }
            }
            if (!cross.sign) continue;
            for (const auto& [index, count] : cross.coefficients) {
                residual[index] -= cross.sign * count;
                capacity[index] -= count;
            }
            --remaining;
        }
        if (before == remaining) {
            throw std::runtime_error("Sign inference stalled with " + std::to_string(remaining)
                                     + " of " + std::to_string(cross_terms.size()) + " cross terms");
        }
    }
    const auto mismatch = std::ranges::find_if(residual, [](int c) { return c != 0; });
    if (mismatch != residual.end()) {
        throw IncompatibleSigns("Coefficient " + std::to_string(mismatch - residual.begin())
                                + " differs by " + std::to_string(*mismatch));
    }

    for (auto& set_signs : signs) {
        for (auto& [cycle, index] : set_signs) index = components.root(index).second;
    }
    return signs;
}

template <std::size_t edges>
std::size_t verify_pair(const std::array<Edge, edges>& graph) {
    constexpr int unmarked = static_cast<int>(edges) - 2;
    constexpr int subsets = 1 << unmarked;
    const auto code = encodings<unmarked>();
    std::array<std::vector<int>, 4> sectors;
    std::vector<CycleTerms> terms(subsets);
    const Edge e = graph[unmarked], f = graph[unmarked + 1];

    for (unsigned mask = 0; mask < subsets; ++mask) {
        Forest forest;
        bool acyclic = true;
        for (unsigned rest = mask; rest; rest &= rest - 1) {
            if (!forest.add(graph[std::countr_zero(rest)])) {
                acyclic = false;
                break;
            }
        }
        if (!acyclic) continue;
        sectors[0].push_back(code[mask]);
        auto with_e = forest, with_f = forest;
        const bool can_e = with_e.add(e), can_f = with_f.add(f);
        if (can_e) sectors[1].push_back(code[mask]);
        if (can_f) sectors[2].push_back(code[mask]);
        if (!can_e || !can_f) continue;
        if (with_e.add(f)) {
            sectors[3].push_back(code[mask]);
            continue;
        }

        const int cycle_path = path(graph, mask | subsets, f.first, f.second);
        if (cycle_path < 0 || !(cycle_path & subsets)) {
            throw std::runtime_error("Missing cycle through both marks");
        }
        const int cycle = cycle_path ^ subsets;
        for (int set = cycle;; set = (set - 1) & cycle) {
            terms[set][cycle].push_back(code[mask ^ set]);
            if (!set) break;
        }
    }

    std::vector<std::int32_t> coefficients(2 * code.back() + 1);
    for (int a : sectors[1]) for (int b : sectors[2]) ++coefficients[a + b];
    for (int a : sectors[0]) for (int b : sectors[3]) --coefficients[a + b];
    const auto signs = find_signs(terms, code, coefficients);

    std::size_t cycles = 0;
    for (int set = 0; set < subsets; ++set) {
        std::vector<std::pair<int, int>> signed_terms;
        for (const auto& [cycle, monomials] : terms[set]) {
            if (set == cycle) ++cycles;
            for (int monomial : monomials) {
                signed_terms.emplace_back(monomial, signs[set].at(cycle));
            }
        }
        for (const auto& [a, sign_a] : signed_terms) {
            for (const auto& [b, sign_b] : signed_terms) {
                coefficients[code[set] + a + b] -= sign_a * sign_b;
            }
        }
    }
    if (!cycles || std::ranges::any_of(coefficients, [](int c) { return c != 0; })) {
        throw std::runtime_error("Square expansion or strictness check failed");
    }
    return cycles;
}

std::vector<std::array<int, core.size()>> automorphisms() {
    std::array<int, vertices> permutation{};
    std::iota(permutation.begin(), permutation.end(), 0);
    std::vector<std::array<int, core.size()>> actions;
    do {
        std::array<int, core.size()> action{};
        bool preserves_edges = true;
        for (std::size_t i = 0; i < core.size(); ++i) {
            const auto [u, v] = core[i];
            Edge image{permutation[u], permutation[v]};
            if (image.first > image.second) std::swap(image.first, image.second);
            const auto found = std::ranges::find(core, image);
            if (found == core.end()) {
                preserves_edges = false;
                break;
            }
            action[i] = static_cast<int>(found - core.begin());
        }
        if (preserves_edges) actions.push_back(action);
    } while (std::next_permutation(permutation.begin(), permutation.end()));
    return actions;
}

int verify_guo_core() {
    constexpr int unmarked = static_cast<int>(core.size()) - 2;
    std::set<Edge> covered;
    const auto actions = automorphisms();
    int verified = 0, incompatible = 0;
    std::size_t verified_pairs = 0;
    bool guo_pair_verified = false;
    for (int first = 0; first < static_cast<int>(core.size()); ++first) {
        for (int second = first + 1; second < static_cast<int>(core.size()); ++second) {
            if (covered.contains({first, second})) continue;
            auto graph = core;
            std::swap(graph[second], graph[unmarked + 1]);
            std::swap(graph[first], graph[unmarked]);
            const auto [a, b] = core[first];
            const auto [c, d] = core[second];
            std::set<Edge> orbit;
            for (const auto& action : actions) {
                orbit.emplace(std::min(action[first], action[second]),
                              std::max(action[first], action[second]));
            }
            const bool guo_orbit = orbit.contains({unmarked, unmarked + 1});
            std::cout << a << b << ',' << c << d << " (" << orbit.size() << " pairs): ";
            try {
                const auto cycles = verify_pair(graph);
                std::cout << "verified, " << cycles << " cycles through the pair";
                if (guo_orbit) {
                    std::cout << ", contains Guo's pair 01,67";
                    guo_pair_verified = true;
                }
                std::cout << '\n';
                ++verified;
                verified_pairs += orbit.size();
            } catch (const IncompatibleSigns& error) {
                std::cout << "incompatible signs; " << error.what() << '\n';
                ++incompatible;
            } catch (const std::exception& error) {
                std::cerr << error.what() << '\n';
                return 1;
            }
            covered.insert(orbit.begin(), orbit.end());
        }
    }
    std::cout << "Verified " << verified << " orbits covering " << verified_pairs
              << " pairs; incompatible signs in " << incompatible << " orbits covering "
              << covered.size() - verified_pairs << " pairs\n";
    return guo_pair_verified && verified == 7 && incompatible == 3 && verified_pairs == 64
        && covered.size() == 136 ? 0 : 1;
}

void verify_cube_minors() {
    const auto [kept, removed] = cube.front();
    for (bool contract : {false, true}) {
        std::array<Edge, cube.size() - 1> minor;
        std::copy(cube.begin() + 1, cube.end(), minor.begin());
        if (contract) {
            for (auto& [u, v] : minor) {
                if (u == removed) u = kept;
                if (v == removed) v = kept;
            }
        }

        int count = 0;
        for (std::size_t first = 0; first < minor.size(); ++first) {
            for (std::size_t second = first + 1; second < minor.size(); ++second) {
                auto graph = minor;
                std::swap(graph[second], graph[graph.size() - 1]);
                std::swap(graph[first], graph[graph.size() - 2]);
                verify_pair(graph);
                ++count;
            }
        }
        std::cout << (contract ? "Contracted " : "Deleted ") << kept << removed
                  << ": verified " << count << " pairs\n";
    }
}

int main(int argc, char* argv[]) {
    if (argc == 1) return verify_guo_core();
    if (argc != 2 || std::string_view(argv[1]) != "--cube-minors") {
        std::cerr << "Usage: verify_forest_squares [--cube-minors]\n";
        return 2;
    }
    try {
        verify_cube_minors();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
