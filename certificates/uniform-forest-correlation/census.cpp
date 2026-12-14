#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <exception>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

namespace {

constexpr int max_vertices = 10;
constexpr int max_edges = max_vertices * (max_vertices - 1) / 2;
constexpr std::array<std::size_t, max_vertices + 1> graph_counts{
    1, 1, 2, 4, 11, 34, 156, 1044, 12346, 274668, 12005168};

using Count = std::int64_t;
using Mask = unsigned;
using EdgeMask = std::uint64_t;
using Wide = __int128_t;

struct Edge {
    int u;
    int v;
};

constexpr auto edges = [] {
    std::array<Edge, max_edges> result{};
    int i = 0;
    for (int v = 1; v < max_vertices; ++v)
        for (int u = 0; u < v; ++u)
            result[i++] = {u, v};
    return result;
}();

std::string edge_name(int i) {
    return std::to_string(edges[i].u) + "-" + std::to_string(edges[i].v);
}

struct Graph {
    EdgeMask edge_mask = 0;
    std::array<Mask, max_vertices> adj{};

    Graph() = default;

    explicit Graph(EdgeMask mask) {
        for (; mask; mask &= mask - 1)
            toggle(std::countr_zero(mask));
    }

    void toggle(int i) {
        edge_mask ^= EdgeMask{1} << i;
        const auto [u, v] = edges[i];
        adj[u] ^= 1u << v;
        adj[v] ^= 1u << u;
    }
};

Graph parse_graph6(const std::string& line, int n) {
    const int bits = n * (n - 1) / 2;
    if (line.size() != 1 + static_cast<std::size_t>((bits + 5) / 6) ||
        line[0] != n + 63 ||
        !std::all_of(line.begin(), line.end(), [](unsigned char c) { return c >= 63 && c <= 126; }))
        throw std::runtime_error("invalid graph6 record: " + line);

    Graph g;
    for (int i = 0; i < bits; ++i)
        if ((line[1 + i / 6] - 63) & (32 >> (i % 6)))
            g.toggle(i);
    if (bits % 6 && ((line.back() - 63) & ((1 << (6 - bits % 6)) - 1)))
        throw std::runtime_error("nonzero graph6 padding");
    return g;
}

std::string graph6(EdgeMask mask, int n) {
    const int bits = n * (n - 1) / 2;
    std::string line(1 + (bits + 5) / 6, '?');
    line[0] += n;
    for (; mask; mask &= mask - 1) {
        const int i = std::countr_zero(mask);
        line[1 + i / 6] += 32 >> (i % 6);
    }
    return line;
}

bool connected(const Graph& g, Mask vertices) {
    Mask seen = 0;
    Mask todo = vertices & -vertices;
    while (todo) {
        const int v = std::countr_zero(todo);
        todo &= todo - 1;
        seen |= 1u << v;
        todo |= g.adj[v] & vertices & ~seen;
    }
    return seen == vertices;
}

bool biconnected(const Graph& g, int n) {
    const Mask vertices = (1u << n) - 1;
    for (int v = 0; v < n; ++v)
        if (!connected(g, vertices ^ (1u << v)))
            return false;
    return true;
}

Count tree_count(const Graph& g, Mask vertices) {
    if (std::has_single_bit(vertices))
        return 1;
    if (!connected(g, vertices))
        return 0;

    std::array<int, max_vertices - 1> index{};
    int size = 0;
    for (Mask rest = vertices & (vertices - 1); rest; rest &= rest - 1)
        index[size++] = std::countr_zero(rest);

    // Bareiss elimination on a positive definite Laplacian cofactor.
    Count laplacian[max_vertices - 1][max_vertices - 1]{};
    for (int i = 0; i < size; ++i) {
        laplacian[i][i] = std::popcount(g.adj[index[i]] & vertices);
        for (int j = 0; j < i; ++j)
            laplacian[i][j] = -static_cast<Count>((g.adj[index[i]] >> index[j]) & 1);
    }
    Count previous = 1;
    for (int pivot = 0; pivot < size - 1; ++pivot) {
        const Count diagonal = laplacian[pivot][pivot];
        for (int i = pivot + 1; i < size; ++i)
            for (int j = pivot + 1; j <= i; ++j)
                laplacian[i][j] =
                    (diagonal * laplacian[i][j] - laplacian[i][pivot] * laplacian[j][pivot]) /
                    previous;
        previous = diagonal;
    }
    return laplacian[size - 1][size - 1];
}

Count tree_count_by_cuts(const Graph& g, Mask vertices,
                         const std::array<Count, 1 << max_vertices>& trees) {
    if (std::has_single_bit(vertices))
        return 1;
    const int root = std::countr_zero(vertices);
    const Mask rest = vertices & (vertices - 1);
    const Mask second = rest & -rest;
    const Mask optional = rest ^ second;
    Count total = 0;
    // Remove the first edge on the tree path from root to second.
    for (Mask extra = optional;; extra = (extra - 1) & optional) {
        const Mask side = extra | second;
        total += trees[side] * trees[vertices ^ side] * std::popcount(g.adj[root] & side);
        if (!extra)
            return total;
    }
}

Count forest_count(const Graph& g, int n, bool check_trees = false) {
    std::array<Count, 1 << max_vertices> trees{};
    std::array<Count, 1 << max_vertices> forests{};
    forests[0] = 1;

    const Mask limit = 1u << n;
    for (Mask vertices = 1; vertices < limit; ++vertices) {
        trees[vertices] = tree_count(g, vertices);
        if (check_trees && trees[vertices] != tree_count_by_cuts(g, vertices, trees))
            throw std::runtime_error("two tree counts disagree for " + graph6(g.edge_mask, n) +
                                     ", vertex mask " + std::to_string(vertices));
        // Take the tree component containing the least vertex first.
        const Mask rest = vertices & (vertices - 1);
        for (Mask outside = rest; outside; outside = (outside - 1) & rest)
            forests[vertices] += trees[vertices ^ outside] * forests[outside];
        forests[vertices] += trees[vertices];
    }
    return forests[limit - 1];
}

using Profile = std::array<std::uint64_t, max_vertices>;

Profile vertex_profiles(const Graph& g, int n) {
    std::array<int, max_vertices> degree{};
    for (int i = 0; i < n; ++i)
        degree[i] = std::popcount(g.adj[i]);

    Profile profile{};
    for (int i = 0; i < n; ++i) {
        // Pack the histogram of neighbour degrees into four-bit bins.
        for (Mask neighbours = g.adj[i]; neighbours; neighbours &= neighbours - 1) {
            const int j = std::countr_zero(neighbours);
            profile[i] += std::uint64_t{1} << (4 * degree[j]);
        }
    }
    return profile;
}

std::uint64_t mix(std::uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

std::uint64_t fingerprint(const Graph& g, int n) {
    const auto profile = vertex_profiles(g, n);
    std::array<std::uint64_t, max_vertices> colour{};
    for (int i = 0; i < n; ++i)
        colour[i] = mix(profile[i] + 1);
    std::uint64_t result = 0;
    for (int i = 0; i < n; ++i) {
        auto signature = std::rotl(colour[i], 21);
        for (Mask neighbours = g.adj[i]; neighbours; neighbours &= neighbours - 1)
            signature += colour[std::countr_zero(neighbours)];
        result += mix(signature);
    }
    return result;
}

bool match(const Graph& a, const Graph& b, const std::array<Mask, max_vertices>& candidates,
           const std::array<int, max_vertices>& order, int n, int depth,
           std::array<int, max_vertices>& image, Mask unused) {
    if (depth == n)
        return true;

    const int v = order[depth];
    for (Mask options = candidates[v] & unused; options; options &= options - 1) {
        const int w = std::countr_zero(options);
        bool agrees = true;
        for (int i = 0; i < depth; ++i) {
            const int u = order[i];
            if (((a.adj[v] >> u) & 1) != ((b.adj[w] >> image[u]) & 1)) {
                agrees = false;
                break;
            }
        }
        if (agrees) {
            image[v] = w;
            if (match(a, b, candidates, order, n, depth + 1, image, unused ^ (1u << w)))
                return true;
        }
    }
    return false;
}

bool isomorphic(const Graph& a, const Graph& b, int n) {
    if (a.edge_mask == b.edge_mask)
        return true;

    const auto pa = vertex_profiles(a, n);
    const auto pb = vertex_profiles(b, n);
    std::array<Mask, max_vertices> candidates{};
    std::array<int, max_vertices> order{}, image{};
    std::iota(order.begin(), order.end(), 0);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (pa[i] == pb[j])
                candidates[i] |= 1u << j;
    std::sort(order.begin(), order.begin() + n, [&](int i, int j) {
        return std::popcount(candidates[i]) < std::popcount(candidates[j]);
    });
    return match(a, b, candidates, order, n, 0, image, (1u << n) - 1);
}

struct Entry {
    EdgeMask mask;
    Count count;
    std::size_t next;
};

class Catalogue {
    const int n;
    std::unordered_map<std::uint64_t, std::size_t> buckets;
    std::vector<Entry> entries;
    static constexpr auto end = std::size_t(-1);

public:
    explicit Catalogue(int n) : n(n) {
        buckets.reserve(graph_counts[n]);
        entries.reserve(graph_counts[n]);
    }

    void add(const Graph& g, Count count) {
        auto bucket = buckets.try_emplace(fingerprint(g, n), end).first;
        for (std::size_t i = bucket->second; i != end; i = entries[i].next)
            if (isomorphic(g, Graph(entries[i].mask), n))
                throw std::runtime_error("two input graphs are isomorphic");
        entries.push_back({g.edge_mask, count, bucket->second});
        bucket->second = entries.size() - 1;
    }

    void check_complete() const {
        if (entries.size() != graph_counts[n])
            throw std::runtime_error("graph count differs from A000088");
        std::cerr << entries.size() << " graphs, " << buckets.size() << " distinct fingerprints\n";
    }

    Count get(const Graph& g) const {
        auto bucket = buckets.find(fingerprint(g, n));
        if (bucket == buckets.end())
            throw std::runtime_error("missing graph from complete catalogue");

        // A singleton must be the right class because the catalogue is complete.
        const auto& first = entries[bucket->second];
        if (first.next == end)
            return first.count;

        for (std::size_t i = bucket->second; i != end; i = entries[i].next)
            if (isomorphic(g, Graph(entries[i].mask), n))
                return entries[i].count;
        throw std::runtime_error("no isomorphic graph in matching bucket");
    }

    const auto& graphs() const { return entries; }
};

struct EdgeBlocks {
    std::array<int, max_edges> block{}, stack{};
    std::array<int, max_vertices> depth{};
    int size = 0;

    int visit(const Graph& g, int u, int parent, int level) {
        depth[u] = level;
        int low = level;
        for (Mask neighbours = g.adj[u]; neighbours; neighbours &= neighbours - 1) {
            const int v = std::countr_zero(neighbours);
            if (v == parent)
                continue;
            const int hi = std::max(u, v);
            const int i = hi * (hi - 1) / 2 + std::min(u, v);
            if (depth[v] == 0) {
                stack[size++] = i;
                const int child_low = visit(g, v, u, level + 1);
                if (child_low >= level) {
                    int j;
                    do {
                        j = stack[--size];
                        block[j] = i;
                    } while (j != i);
                }
                low = std::min(low, child_low);
            } else if (depth[v] < level) {
                stack[size++] = i;
                low = std::min(low, depth[v]);
            }
        }
        return low;
    }

    EdgeBlocks(const Graph& g, int n) {
        for (int u = 0; u < n; ++u)
            if (!depth[u])
                visit(g, u, -1, 1);
    }
};

struct Witness {
    Count margin = 0;
    Count total = 0;
    EdgeMask mask = 0;
    int e = 0;
    int f = 0;

    void consider(Count candidate, Count count, EdgeMask graph, int i, int j) {
        if (total == 0 || Wide(candidate) * total * total < Wide(margin) * count * count)
            *this = {candidate, count, graph, i, j};
    }

    void print(int n) const {
        if (total)
            std::cout << margin << ',' << total << ',' << graph6(mask, n) << ','
                      << edge_name(e) << ',' << edge_name(f);
        else
            std::cout << ",,,,";
    }
};

struct Summary {
    std::uint64_t graphs = 0;
    std::uint64_t pairs = 0;
    std::uint64_t positive = 0;
    std::uint64_t negative = 0;
    std::uint64_t zero_within_block = 0;
    std::uint64_t nonzero_between_blocks = 0;
    Witness minimum;

    void absorb(const Summary& other) {
        graphs += other.graphs;
        pairs += other.pairs;
        positive += other.positive;
        negative += other.negative;
        zero_within_block += other.zero_within_block;
        nonzero_between_blocks += other.nonzero_between_blocks;
        const auto& w = other.minimum;
        if (w.total)
            minimum.consider(w.margin, w.total, w.mask, w.e, w.f);
    }
};

template <typename Function>
void for_ranges(std::size_t size, int workers, Function function) {
    std::vector<std::exception_ptr> errors(workers);
    auto run = [&](int worker) {
        try {
            function(worker, size * worker / workers, size * (worker + 1) / workers);
        } catch (...) {
            errors[worker] = std::current_exception();
        }
    };
    std::vector<std::jthread> threads;
    for (int worker = 1; worker < workers; ++worker)
        threads.emplace_back(run, worker);
    run(0);
    threads.clear();
    for (const auto& error : errors)
        if (error)
            std::rethrow_exception(error);
}

using Report = std::array<Summary, max_edges + 1>;

void census_range(const Catalogue& catalogue, int n, bool biconnected_only,
                  std::size_t begin, std::size_t end, Report& summary) {
    for (std::size_t index = begin; index < end; ++index) {
        const auto& entry = catalogue.graphs()[index];
        const auto mask = entry.mask;
        Graph g(mask);
        if (biconnected_only && !biconnected(g, n))
            continue;
        const EdgeBlocks blocks(g, n);
        auto& row = summary[std::popcount(mask)];
        ++row.graphs;

        std::array<Count, max_edges> single{};
        for (auto remaining = mask; remaining; remaining &= remaining - 1) {
            const int i = std::countr_zero(remaining);
            g.toggle(i);
            single[i] = catalogue.get(g);
            g.toggle(i);
        }
        for (auto remaining = mask; remaining; remaining &= remaining - 1) {
            const int i = std::countr_zero(remaining);
            g.toggle(i);
            for (auto other = remaining & (remaining - 1); other; other &= other - 1) {
                const int j = std::countr_zero(other);
                g.toggle(j);
                const Count margin = single[i] * single[j] - entry.count * catalogue.get(g);
                g.toggle(j);

                ++row.pairs;
                row.positive += margin > 0;
                row.negative += margin < 0;
                row.zero_within_block += margin == 0 && blocks.block[i] == blocks.block[j];
                row.nonzero_between_blocks += margin != 0 && blocks.block[i] != blocks.block[j];
                if (margin)
                    row.minimum.consider(margin, entry.count, mask, i, j);
            }
            g.toggle(i);
        }
    }
}

bool census(const Catalogue& catalogue, int n, int workers, bool biconnected_only) {
    std::vector<Report> partial(workers);
    for_ranges(catalogue.graphs().size(), workers, [&](int worker, auto begin, auto end) {
        census_range(catalogue, n, biconnected_only, begin, end, partial[worker]);
    });
    Report summary{};
    for (const auto& report : partial)
        for (std::size_t i = 0; i < report.size(); ++i)
            summary[i].absorb(report[i]);

    std::cout << "edges,graphs,pairs,positive,negative,zero_within_block,nonzero_between_blocks,"
                 "min_nonzero_margin,witness_forests,witness_graph6,edge_e,edge_f\n";
    bool passes = true;
    for (int i = 0; i <= n * (n - 1) / 2; ++i) {
        const auto& row = summary[i];
        std::cout << i << ',' << row.graphs << ',' << row.pairs << ',' << row.positive
                  << ',' << row.negative << ',' << row.zero_within_block << ','
                  << row.nonzero_between_blocks << ',';
        row.minimum.print(n);
        std::cout << '\n';
        passes &= row.negative == 0 && row.zero_within_block == 0 && row.nonzero_between_blocks == 0;
    }
    return passes;
}

void add_batch(Catalogue& catalogue, int n, int workers, std::vector<Graph>& batch) {
    std::vector<Count> counts(batch.size());
    for_ranges(batch.size(), workers, [&](int, auto begin, auto end) {
        for (std::size_t i = begin; i < end; ++i)
            counts[i] = forest_count(batch[i], n);
    });
    for (std::size_t i = 0; i < batch.size(); ++i)
        catalogue.add(batch[i], counts[i]);
    batch.clear();
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const char* usage = "usage: census ORDER [--counts | --check-trees | "
                            "[--biconnected-only] [--workers N]] < graphs.g6";
        if (argc < 2)
            throw std::runtime_error(usage);

        const std::string mode = argc == 3 ? argv[2] : "";
        const bool counts_only = mode == "--counts";
        const bool check_trees = mode == "--check-trees";
        bool biconnected_only = false;
        int workers = 1;
        if (!counts_only && !check_trees) {
            for (int i = 2; i < argc; ++i) {
                const std::string option = argv[i];
                if (option == "--biconnected-only")
                    biconnected_only = true;
                else if (option == "--workers" && i + 1 < argc) {
                    std::string argument = argv[++i];
                    std::size_t end = 0;
                    workers = std::stoi(argument, &end);
                    if (end != argument.size() || workers < 1 || workers > 64)
                        throw std::runtime_error("worker count must be between 1 and 64");
                } else
                    throw std::runtime_error(usage);
            }
        }

        const int n = std::stoi(argv[1]);
        if (n < 1 || n > max_vertices)
            throw std::runtime_error("order must be between 1 and 10");
        if (biconnected_only && n < 3)
            throw std::runtime_error("biconnected census requires at least three vertices");
        Catalogue catalogue(n);
        constexpr std::size_t batch_size = 8192;
        std::vector<Graph> batch;
        batch.reserve(batch_size);
        std::size_t checked = 0;
        std::string line;
        while (std::getline(std::cin, line)) {
            auto g = parse_graph6(line, n);
            if (counts_only)
                std::cout << line << ',' << forest_count(g, n) << '\n';
            else if (check_trees) {
                forest_count(g, n, true);
                ++checked;
            } else {
                batch.push_back(g);
                if (batch.size() == batch_size)
                    add_batch(catalogue, n, workers, batch);
            }
        }
        if (std::cin.bad())
            throw std::runtime_error("failed to read graph catalogue");
        if (check_trees) {
            if (checked != graph_counts[n])
                throw std::runtime_error("graph count differs from A000088");
            std::cout << "Tree counts agree on all induced subgraphs of " << checked << " graphs\n";
            return 0;
        }
        if (counts_only)
            return 0;
        if (!batch.empty())
            add_batch(catalogue, n, workers, batch);
        catalogue.check_complete();
        return census(catalogue, n, workers, biconnected_only) ? 0 : 2;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
