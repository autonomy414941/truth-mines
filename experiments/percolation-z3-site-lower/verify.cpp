#include <algorithm>
#include <gmpxx.h>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <thread>
#include <vector>

namespace {
constexpr int width = 53;
constexpr int volume = width * width * width;
constexpr int origin = volume / 2;
constexpr int absent = 99;
constexpr std::array<int, 6> directions{1, -1, width, -width, width * width, -width * width};
constexpr std::uint32_t all_types = (1u << 30) - 1;
using U128 = unsigned __int128;
using Matrix = std::array<std::array<U128, 9>, 9>;

static_assert(sizeof(unsigned long) == sizeof(std::uint64_t));
constexpr int max_group_sites = 6;
constexpr std::uint64_t scale = std::uint64_t{1} << 60;
constexpr int denominator = 1000000;

std::uint64_t upward(const mpz_class& n, const mpz_class& d) {
    const mpz_class rounded = (n * scale + d - 1) / d;
    return rounded.get_ui();
}

std::uint64_t multiply(std::uint64_t a, std::uint64_t b) {
    return static_cast<std::uint64_t>((U128{a} * b + scale - 1) >> 60);
}

mpz_class power(int base, int exponent) {
    mpz_class result = 1;
    for (int k = 0; k < exponent; ++k) result *= base;
    return result;
}

struct Weights {
    std::array<std::uint64_t, 64> supersets{};
    std::array<std::array<std::uint64_t, 7>, 7> population{}, probabilities{};
    std::vector<std::uint64_t> base;

    Weights(int p, int length) {
        const int q = denominator - p;
        for (unsigned clause = 0; clause < 64; ++clause)
            for (unsigned outcome = 0; outcome < 64; ++outcome)
                if ((outcome & clause) == clause)
                    supersets[clause] |= std::uint64_t{1} << outcome;
        for (int n = 0; n <= max_group_sites; ++n) {
            for (unsigned outcome = 0; outcome < (1u << n); ++outcome)
                population[n][std::popcount(outcome)] |= std::uint64_t{1} << outcome;
            for (int k = 0; k <= n; ++k)
                probabilities[n][k] = upward(power(p, k) * power(q, n - k), power(denominator, n));
        }
        for (int f = 0; f <= 6 * length; ++f)
            base.push_back(upward(power(p, length) * power(q, f), power(denominator, length + f)));
    }

    std::uint64_t weight(int sites, std::uint64_t forbidden) const {
        std::uint64_t total = 0;
        for (int k = 0; k <= sites; ++k)
            total += std::popcount(population[sites][k] & ~forbidden) * probabilities[sites][k];
        return std::min(total, scale);
    }
};

struct Types {
    std::array<std::uint32_t, volume> containing{};
    std::array<std::uint64_t, volume> site_bit{};
    std::array<std::uint64_t, 30> sites{};
    std::array<int, 30> orbit{};
    std::array<int, 9> orbit_size{};
    std::vector<int> radius_two;

    Types() {
        int count = 0;
        for (int d = 0; d < 6; ++d) {
            for (int e = 0; e < 6; ++e) {
                if (e == (d ^ 1)) continue;
                const int first = origin + directions[d];
                const int second = first + directions[e];
                const auto add = [&, this](int site) {
                    if (site != origin) containing[site] |= 1u << count;
                };
                add(first);
                add(second);
                for (int offset : directions) {
                    add(first + offset);
                    add(second + offset);
                }
                orbit[count] = d / 2 * 3 + e / 2;
                ++orbit_size[orbit[count]];
                ++count;
            }
        }
        int bit = 0;
        for (int site = 0; site < volume; ++site) {
            if (!containing[site]) continue;
            if (bit == 64) throw std::logic_error("predecessor neighborhood too large");
            site_bit[site] = std::uint64_t{1} << bit++;
            for (int type = 0; type < 30; ++type) {
                if ((containing[site] >> type) & 1u) sites[type] |= site_bit[site];
            }
        }
        for (int x = -2; x <= 2; ++x)
            for (int y = -2; y <= 2; ++y)
                for (int z = -2; z <= 2; ++z)
                    if (std::abs(x) + std::abs(y) + std::abs(z) <= 2)
                        radius_two.push_back(x + width * y + width * width * z);
    }
};

struct Detour {
    std::array<int, 3> sites;
    int size;
    std::uint32_t blocked;
};

struct Group {
    int size = 0;
    std::uint64_t forbidden = 0;
};

struct Result {
    Matrix upper{};
    std::uint64_t walks = 0, extensions = 0;
};

class Walks {
public:
    Walks(const Types& types_, const Weights& weights_, int length_, int max_detour_,
          int shard_, int shards_, int rank_mode_, int group_limit_)
        : types(types_), weights(weights_), length(length_), max_detour(max_detour_),
          shard(shard_), shards(shards_), rank_mode(rank_mode_), group_limit(group_limit_),
          on_path(volume), forced(volume), degree(volume), earliest(volume, absent),
          near(volume, absent), position(volume), occupied(volume, -1) {
        for (auto& list : detours) list.reserve(128);
        groups.reserve(128);
    }

    Result run() {
        int no_flags = 0;
        int flags[7]{};
        enter(origin, 0, flags, no_flags);
        path[0] = origin;
        visit(0, 0, 0, all_types);
        return result;
    }

private:
    const Types& types;
    const Weights& weights;
    int length, max_detour, shard, shards, rank_mode, group_limit;
    int branch = 0, forced_count = 0;
    std::uint64_t forced_near = 0;
    std::vector<unsigned char> on_path, forced, degree, earliest, near, position;
    std::vector<int> occupied;
    std::array<int, 24> path{}, move_axis{};
    std::array<std::vector<Detour>, 2> detours;
    std::vector<Group> groups, far_groups;
    std::vector<Detour> near_detours, far_detours;
    std::vector<int> marked;
    Result result{};

    void close(int site, int* flags, int& count) {
        if (forced[site]) return;
        if (on_path[site]) throw std::logic_error("closed path vertex");
        forced[site] = true;
        ++forced_count;
        forced_near |= types.site_bit[site];
        flags[count++] = site;
    }

    void enter(int site, int j, int* flags, int& count) {
        on_path[site] = true;
        for (int offset : directions) {
            const int neighbor = site + offset;
            if (earliest[neighbor] <= j - 3) close(neighbor, flags, count);
            if (degree[neighbor]++ == 0) earliest[neighbor] = j;
        }
        if (max_detour == 3)
            for (int offset : types.radius_two)
                if (near[site + offset] == absent) near[site + offset] = j;
    }

    void leave(int site, int j, const int* flags, int count) {
        while (count > 0) {
            const int closed = flags[--count];
            forced[closed] = false;
            --forced_count;
            forced_near &= ~types.site_bit[closed];
        }
        if (max_detour == 3)
            for (int offset : types.radius_two)
                if (near[site + offset] == j) near[site + offset] = absent;
        for (int offset : directions) {
            const int neighbor = site + offset;
            if (--degree[neighbor] == 0) earliest[neighbor] = absent;
        }
        on_path[site] = false;
    }

    bool exterior(int site) const { return !on_path[site] && !forced[site]; }

    std::array<int, 6> priorities(int endpoint, int j) const {
        const std::array<int, 3> coord{
            endpoint % width - width / 2,
            endpoint / width % width - width / 2,
            endpoint / (width * width) - width / 2};
        std::array<int, 6> rank{};
        for (int d = 0; d < 6; ++d) {
            const int axis = d / 2;
            const int oriented = (d & 1) ? -coord[axis] : coord[axis];
            switch (rank_mode) {
            case 0: rank[d] = axis; break;
            case 1: rank[d] = (j & 1) ? 2 - axis : axis; break;
            case 2: rank[d] = -3 * oriented + axis; break;
            case 3: rank[d] = 3 * oriented + axis; break;
            case 4: rank[d] = ((j & 1) ? -3 : 3) * oriented + axis; break;
            }
        }
        return rank;
    }

    void list_detours(int j, const std::array<int, 6>& rank, int parent) {
        if (max_detour == 0 || j < 3) return;
        const int endpoint = path[j];
        for (int d = 0; d < 6; ++d) {
            const int a = endpoint + directions[d];
            const int tie = rank[d] < rank[parent];
            if (!exterior(a)) continue;
            const int pair_cutoff = j - 4 + tie;
            const int triple_cutoff = j - 5 + tie;
            if (max_detour == 3 && triple_cutoff < 0 && near[a] > pair_cutoff) continue;
            for (int offset : directions) {
                const int b = a + offset;
                if (!exterior(b)) continue;
                if (earliest[b] <= pair_cutoff) {
                    detours[0].push_back({{a, b, 0}, 2, types.containing[a] | types.containing[b]});
                    continue;
                }
                if (max_detour < 3 || near[b] > triple_cutoff) continue;
                for (int step : directions) {
                    const int c = b + step;
                    if (c != a && exterior(c) && earliest[c] <= triple_cutoff)
                        detours[1].push_back({{a, b, c}, 3, types.containing[a] | types.containing[b] | types.containing[c]});
                }
            }
        }
    }

    void add_group_constraints(const std::vector<Detour>& list, std::uint32_t type) {
        for (const auto& candidate : list) {
            if (candidate.blocked & type) continue;
            int group = -1;
            int missing = 0;
            bool joins_two_groups = false;
            for (int k = 0; k < candidate.size; ++k) {
                const int owner = occupied[candidate.sites[k]];
                if (owner < 0) ++missing;
                else {
                    if (group >= 0 && group != owner) joins_two_groups = true;
                    group = owner;
                }
            }
            if (joins_two_groups || missing > group_limit ||
                (group >= 0 && groups[group].size + missing > group_limit))
                continue;

            if (group < 0) {
                group = static_cast<int>(groups.size());
                groups.emplace_back();
            }
            auto& cluster = groups[group];
            unsigned clause = 0;
            for (int k = 0; k < candidate.size; ++k) {
                const int site = candidate.sites[k];
                if (occupied[site] < 0) {
                    occupied[site] = group;
                    position[site] = cluster.size++;
                    marked.push_back(site);
                }
                clause |= 1u << position[site];
            }
            cluster.forbidden |= weights.supersets[clause];
        }
    }

    std::uint64_t factor() const {
        std::uint64_t value = scale;
        for (const auto& group : groups)
            value = multiply(value, weights.weight(group.size, group.forbidden));
        return value;
    }

    void unmark(std::size_t from) {
        while (marked.size() > from) {
            occupied[marked.back()] = -1;
            marked.pop_back();
        }
    }

    void accumulate(unsigned used, std::uint32_t alive) {
        ++result.walks;
        const int mult = 1 << std::popcount(used);
        result.extensions += static_cast<std::uint64_t>(mult) * std::popcount(alive);
        far_detours.clear();
        near_detours.clear();
        for (const auto& list : detours) {
            for (const auto& detour : list) {
                bool valid = true;
                for (int k = 0; k < detour.size; ++k)
                    if (!exterior(detour.sites[k])) valid = false;
                if (valid && (detour.blocked & alive) != alive)
                    (detour.blocked ? near_detours : far_detours).push_back(detour);
            }
        }
        add_group_constraints(far_detours, 0);
        const auto far_marked = marked.size();
        if (!near_detours.empty()) far_groups = groups;

        std::array<std::uint32_t, 30> classes{alive};
        int class_count = 1;
        for (const auto& detour : near_detours) {
            const int previous_count = class_count;
            for (int i = 0; i < previous_count; ++i) {
                const std::uint32_t blocked = classes[i] & detour.blocked;
                if (blocked && blocked != classes[i]) {
                    classes[i] ^= blocked;
                    classes[class_count++] = blocked;
                }
            }
        }

        const int column = 3 * move_axis[length] + move_axis[length - 1];
        for (int i = 0; i < class_count; ++i) {
            std::uint32_t members = classes[i];
            const std::uint32_t representative = members & (~members + 1u);
            add_group_constraints(near_detours, representative);
            const auto detour_factor = factor();
            while (members) {
                const int type = std::countr_zero(members);
                members &= members - 1;
                const int f = forced_count - std::popcount(forced_near & types.sites[type]);
                const auto weight = multiply(weights.base[f], detour_factor);
                result.upper[types.orbit[type]][column] += U128{weight} * mult;
            }
            unmark(far_marked);
            if (!near_detours.empty() && i + 1 < class_count) groups = far_groups;
        }
        unmark(0);
        groups.clear();
    }

    void visit(int j, unsigned used, int incoming, std::uint32_t alive) {
        if (j == length) {
            accumulate(used, alive);
            return;
        }
        for (int d = 0; d < 6; ++d) {
            const unsigned axis = 1u << (d / 2);
            if (!(used & axis) && (d & 1)) continue;
            const int next = path[j] + directions[d];
            if (on_path[next] || degree[next] != 1 || !(alive & ~types.containing[next])) continue;
            if (j == 3 && branch++ % shards != shard) continue;

            int flags[7], count = 0;
            enter(next, j + 1, flags, count);
            const auto rank = priorities(next, j + 1);
            if (j > 0 && incoming / 2 != d / 2 && rank[incoming ^ 1] < rank[d ^ 1])
                close(path[j - 1] + directions[d], flags, count);
            path[j + 1] = next;
            move_axis[j + 1] = d / 2;
            const auto before_pairs = detours[0].size(), before_triples = detours[1].size();
            list_detours(j + 1, rank, d ^ 1);
            visit(j + 1, used | axis, d, alive & ~types.containing[next]);
            detours[0].resize(before_pairs);
            detours[1].resize(before_triples);
            leave(next, j + 1, flags, count);
        }
    }
};

std::array<std::uint64_t, 9> witness(const Matrix& matrix, const Types& types) {
    std::array<long double, 9> vector;
    vector.fill(1);
    for (int iteration = 0; iteration < 100; ++iteration) {
        std::array<long double, 9> next{};
        for (int i = 0; i < 9; ++i)
            for (int j = 0; j < 9; ++j)
                next[i] += static_cast<long double>(matrix[i][j]) * vector[j] / types.orbit_size[i];
        const auto norm = *std::max_element(next.begin(), next.end());
        if (!(norm > 0)) throw std::logic_error("empty transfer matrix");
        for (int i = 0; i < 9; ++i) vector[i] = next[i] / norm;
    }
    std::array<std::uint64_t, 9> result{};
    for (int i = 0; i < 9; ++i) result[i] = 1 + static_cast<std::uint64_t>(1e9L * vector[i]);
    return result;
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 7) {
        std::cerr << "usage: verify LENGTH MAX_DETOUR PPM WORKERS RANK_MODE GROUP_LIMIT\n";
        return 2;
    }
    const int length = std::stoi(argv[1]), max_detour = std::stoi(argv[2]), p = std::stoi(argv[3]);
    const int workers = std::stoi(argv[4]), rank_mode = std::stoi(argv[5]), group_limit = std::stoi(argv[6]);
    if (length < 4 || length > 20 || (max_detour != 0 && max_detour != 2 && max_detour != 3) ||
        p <= 0 || p >= denominator || workers < 1 || workers > 32 || rank_mode < 0 || rank_mode > 4 ||
        group_limit < 3 || group_limit > max_group_sites)
        return 2;

    const Types types;
    const Weights weights(p, length);
    Result total;
    std::vector<Result> results(workers);
    std::vector<std::thread> threads;
    for (int worker = 0; worker < workers; ++worker)
        threads.emplace_back([&, worker] {
            results[worker] = Walks(types, weights, length, max_detour, worker, workers,
                                    rank_mode, group_limit).run();
        });
    for (auto& thread : threads) thread.join();
    for (const auto& part : results) {
        total.walks += part.walks;
        total.extensions += part.extensions;
        for (int i = 0; i < 9; ++i)
            for (int j = 0; j < 9; ++j)
                total.upper[i][j] += part.upper[i][j];
    }

    const auto v = witness(total.upper, types);
    bool pass = true;
    double ratio = 0;
    std::cout << "length " << length << " max_detour " << max_detour << " ppm " << p
              << " rank_mode " << rank_mode << " group_limit " << group_limit << '\n'
              << "orbit_representatives " << total.walks << " full_extensions " << total.extensions << '\n'
              << "vector";
    for (auto entry : v) std::cout << ' ' << entry;
    std::cout << "\nscaled_matrix\n";
    for (int i = 0; i < 9; ++i) {
        mpz_class product = 0;
        for (int j = 0; j < 9; ++j) {
            const U128 sum = total.upper[i][j];
            mpz_class entry{static_cast<std::uint64_t>(sum >> 64)};
            entry <<= 64;
            entry += static_cast<std::uint64_t>(sum);
            std::cout << entry << (j == 8 ? '\n' : ' ');
            product += entry * v[j];
        }
        const mpz_class target = mpz_class{scale} * types.orbit_size[i] * v[i];
        pass &= product < target;
        ratio = std::max(ratio, product.get_d() / target.get_d());
    }
    std::cout << std::setprecision(12) << "max_ratio_approx " << ratio << '\n'
              << (pass ? "CONTRACTION" : "NOT CERTIFIED") << '\n';
    return pass ? 0 : 1;
}
