// Verify a cover by base orbits and an exact maximum completion for each.
// The deleted bit is zero on the base.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <future>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace mixed {
using Rows = std::vector<int>;
using Matrix = std::vector<Rows>;
using Block = std::uint64_t;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

// In a full word the quotient by volume is the distinguished bit.
// The residue is a section word, binary part in the low b bits.
struct Space {
    int b, t, distance, volume, mask;
    std::vector<std::array<int, 13>> symbols;
    Rows trits;
    std::vector<unsigned> descent, twos;

    Space(int bits, int ternary, int d) : b(bits), t(ternary), distance(d) {
        require(b >= 0 && b <= 12 && t >= 0 && t <= 6 && b + t <= 13, "bad lengths");
        volume = 1 << b;
        mask = volume - 1;
        for (int j = 0; j < t; ++j) volume *= 3;
        symbols.resize(volume);
        trits.resize(volume);
        descent.resize(volume);
        twos.resize(volume);
        for (int x = 0; x < volume; ++x) {
            for (int j = 0; j < b; ++j) symbols[x][j] = (x >> j) & 1;
            int z = x >> b;
            for (int j = b; j < b+t; ++j, z /= 3) {
                symbols[x][j] = z % 3;
                // One-hot encoding. Each unequal digit contributes two to XOR weight.
                trits[x] = 8 * trits[x] + (1 << (z % 3));
            }
            for (int j = 0; j < b+t; ++j) {
                if (j && symbols[x][j] < symbols[x][j-1]) descent[x] |= 1u << j;
                if (symbols[x][j] == 2) twos[x] |= 1u << j;
            }
        }
    }

    int ternary(int x, int y) const {
        return std::popcount(unsigned(trits[x] ^ trits[y])) / 2;
    }

    int shortened(int x, int y) const {
        return std::popcount(unsigned((x ^ y) & mask)) + ternary(x, y);
    }

    int full(int x, int y) const {
        return shortened(x % volume, y % volume) + (x / volume != y / volume);
    }

    // Exact normal form for a fixed order of the rows. A column is read
    // in base three after naming symbols 0,1,2 in order of appearance.
    Rows columns(const Rows& rows) const {
        Rows result;
        for (int j = 0; j < b+t; ++j) {
            int names[3] = {-1,-1,-1}, next = 0, value = 0;
            for (int x : rows) {
                int a = symbols[x][j];
                if (names[a] < 0) names[a] = next++;
                value = 3 * value + names[a];
            }
            result.push_back(value);
        }
        std::sort(result.begin(), result.begin() + b);
        std::sort(result.begin() + b, result.end());
        return result;
    }

    Rows candidates(const Rows& base) const {
        Rows result;
        for (int x = 0; x < volume; ++x) {
            int least = distance;
            for (int y : base) {
                least = std::min(least, shortened(x, y));
                if (least < distance - 1) break;
            }
            if (least >= distance - 1) result.push_back(x + volume);
            if (least >= distance) result.push_back(x);
        }
        return result;
    }
};

// The signatures accelerate the search for a permutation. A signature
// match alone never identifies two bases. Only exact column equality can.
struct Base {
    Rows rows;
    Matrix signatures;
    int label = -1;

    Base(const Space& s, const Rows& w) : rows(w) {
        // For each coordinate and symbol, collect the rows using it.
        unsigned uses[13][3] = {};
        for (unsigned i = 0; i < w.size(); ++i)
            for (int j = 0; j < s.b+s.t; ++j)
                uses[j][s.symbols[w[i]][j]] |= 1u << i;
        for (int x : w) {
            Rows key;
            for (int y : w) key.push_back(16 * s.ternary(x,y) + s.shortened(x,y));
            std::sort(key.begin(), key.end());
            // Record information about intersections of the symbol classes
            // containing x. Collisions in this unsigned checksum are harmless.
            unsigned sum = 0;
            for (int j = 0; j < s.b+s.t; ++j) {
                unsigned a = uses[j][s.symbols[x][j]];
                for (int h = 0; h < j; ++h) {
                    unsigned c = uses[h][s.symbols[x][h]];
                    unsigned u = std::popcount(a), v = std::popcount(c);
                    unsigned f = u*v + 256*(u+v) + 2048*std::popcount(a & c)
                                 + 32768*(j >= s.b) + 65536*(h >= s.b);
                    sum += f*f*f;
                }
            }
            key.push_back(int(sum & 0x7fffffffu));
            signatures.push_back(key);
        }
    }

    Matrix index() const {
        Matrix key = signatures;
        std::sort(key.begin(), key.end());
        return key;
    }

    bool equivalent(const Space& s, const Base& other) const {
        if (rows.size() != other.rows.size()) return false;
        if (std::is_permutation(rows.begin(), rows.end(), other.rows.begin())) return true;
        Rows permuted;
        auto match = [&](auto& self, unsigned used) -> bool {
            unsigned i = permuted.size();
            if (i == rows.size()) return s.columns(permuted) == s.columns(rows);
            for (unsigned j = 0; j < rows.size(); ++j) {
                if ((used >> j & 1) || signatures[i] != other.signatures[j]) continue;
                int x = rows[i], y = other.rows[j];
                bool ok = true;
                for (unsigned l = 0; l < i; ++l) {
                    if (s.ternary(x,rows[l]) != s.ternary(y,permuted[l]) ||
                        s.shortened(x,rows[l]) != s.shortened(y,permuted[l])) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) continue;
                permuted.push_back(y);
                if (self(self, used | (1u << j))) return true;
                permuted.pop_back();
            }
            return false;
        };
        return match(match, 0);
    }
};

// A hard size check protects the fixed storage. Every vertex in the
// candidate list is included, with no truncation of the final block.
struct Graph {
    using Set = std::array<Block, 9>;
    std::vector<Set> adj;
    Set all{};
    int blocks;

    Graph(const Space& s, const Rows& vertices) : adj(vertices.size()) {
        require(vertices.size() <= 64 * all.size(), "graph exceeds storage");
        blocks = (vertices.size() + 63) / 64;
        for (unsigned i = 0; i < vertices.size(); ++i) {
            all[i/64] |= Block(1) << (i%64);
            for (unsigned j = 0; j < i; ++j) {
                if (s.full(vertices[i], vertices[j]) >= s.distance) {
                    adj[i][j/64] |= Block(1) << (j%64);
                    adj[j][i/64] |= Block(1) << (i%64);
                }
            }
        }
    }

    // Branch on the first remaining vertex used. Later choices have to
    // belong to its neighbourhood and to the unused tail of this order.
    bool clique(Set remaining, int count, int need) const {
        if (need == 0) return true;
        int available = 0;
        for (int j = 0; j < count; ++j) available += std::popcount(remaining[j]);
        if (need == 1) return available > 0;
        for (int j = count-1; j >= 0; --j) {
            while (remaining[j]) {
                if (available-- < need) return false;
                int i = 64*j + std::countr_zero(remaining[j]);
                remaining[j] &= remaining[j] - 1;
                Set next{};
                for (int l = 0; l <= j; ++l) next[l] = remaining[l] & adj[i][l];
                if (clique(next, j+1, need-1)) return true;
            }
        }
        return false;
    }
};

struct Search {
    Space s;
    int n, r, slack;
    std::map<Matrix, std::vector<Base>> orbits;
    struct Coverage {
        int leaves = 0;
        std::vector<bool> seen;
    } coverage;
    int part = 0, parts = 1, prefixes = 0;

    Search(int b, int t, int d, int baseSize, int forbidden)
        : s(b,t,d), n(baseSize), r(forbidden) {
        require(6 < n && n <= 11 && 0 < r && r < n, "bad section sizes");
        slack = b * (n*n/4) + t * (n*n/3) - s.distance * n*(n-1)/2;
        require(slack >= 0 && slack < 32, "unsupported excess bound");
    }

    void certificate(const Rows& w, const Rows& extra) {
        require(int(w.size()) == n && int(extra.size()) < r, "bad row count");
        for (int x : w) require(0 <= x && x < s.volume, "base out of range");
        for (int x : extra) require(0 <= x && x < 2*s.volume, "extra out of range");
        Rows code = w;
        code.insert(code.end(), extra.begin(), extra.end());
        for (unsigned i = 0; i < code.size(); ++i)
            for (unsigned j = 0; j < i; ++j)
                require(s.full(code[i],code[j]) >= s.distance, "bad witness distance");

        Base base(s,w);
        base.label = coverage.seen.size();
        coverage.seen.push_back(false);
        auto& bucket = orbits[base.index()];
        for (const Base& old : bucket)
            require(!base.equivalent(s, old), "duplicate base orbit");
        bucket.push_back(std::move(base));

        Graph g(s, s.candidates(w));
        require(!g.clique(g.all, g.blocks, int(extra.size())+1), "larger completion");
    }

    // At short prefixes only, keep one representative per isometry
    // class. At full size require membership in the supplied orbit cover.
    bool visit(const Rows& w) {
        if (w.size() > 6 && int(w.size()) < n) return true;
        if (int(w.size()) == n) ++coverage.leaves;
        Base base(s,w);
        auto& bucket = orbits[base.index()];
        for (Base& old : bucket) {
            if (base.equivalent(s,old)) {
                if (old.label >= 0) coverage.seen[old.label] = true;
                return false;
            }
        }
        require(int(w.size()) < n, "missing base orbit");
        bucket.push_back(std::move(base));
        // Each worker enumerates exactly the same distinct five-row
        // prefixes in the same order. Only their descendants are split.
        if (w.size() == 5) return prefixes++ % parts == part;
        return true;
    }

    // Add back a row of maximum incident excess. Break ties by the
    // histogram of ternary distances, largest distance compared first.
    Block tie(const Rows& w, int x, int a) const {
        Block total = Block(1) << (4*s.ternary(x,a));
        for (int y : w) total += Block(1) << (4*s.ternary(y,a));
        return total;
    }

    struct Candidate {
        int word, cost; // excess over d summed against the current prefix
    };

    void extend(Rows& w, const std::vector<Candidate>& candidates, Rows& scores, int used) {
        int k = w.size();
        int limit = slack * k*(k+1)/(n*(n-1)) - used;
        // Column prefixes in each alphabet are normalized and sorted.
        unsigned equal = 0, zero = 0;
        for (int j = 0; j < s.b+s.t; ++j) {
            if (j && j != s.b && std::all_of(w.begin(), w.end(), [&](int x) {
                    return s.symbols[x][j-1] == s.symbols[x][j];
                })) equal |= 1u << j;
            if (j >= s.b && std::all_of(w.begin(), w.end(), [&](int x) {
                    return s.symbols[x][j] == 0;
                })) zero |= 1u << j;
        }
        for (auto [x,cost] : candidates) {
            if (cost > limit || (equal & s.descent[x]) || (zero & s.twos[x])) continue;
            bool ok = true;
            for (int i = 0; i < k; ++i) {
                int score = scores[i] + s.shortened(x,w[i]) - s.distance;
                if (score > cost || (score == cost && tie(w,x,w[i]) > tie(w,x,x))) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            w.push_back(x);
            if (visit(w)) {
                std::vector<Candidate> next;
                int left = slack - used - cost;
                int freq[32] = {};
                for (auto [y,previous] : candidates) {
                    int e = s.shortened(x,y) - s.distance;
                    if (e < 0 || previous + e > left) continue;
                    ++freq[previous + e];
                    next.push_back({y, previous + e});
                }
                // Even ignoring their mutual excesses, all remaining
                // rows together must fit within the available slack.
                int need = n-k-1;
                for (int e = 0; e <= left && need > 0; ++e) {
                    int take = std::min(freq[e], need);
                    need -= take;
                    left -= take * e;
                }
                if (!need && left >= 0) {
                    for (int i = 0; i < k; ++i) scores[i] += s.shortened(x,w[i]) - s.distance;
                    scores.push_back(cost);
                    extend(w, next, scores, used + cost);
                    scores.pop_back();
                    for (int i = 0; i < k; ++i) scores[i] -= s.shortened(x,w[i]) - s.distance;
                }
            }
            w.pop_back();
        }
    }

    void exhaust() {
        Rows w{0}, scores{0};
        std::vector<Candidate> candidates;
        for (int x = 0; x < s.volume; ++x)
            if (s.shortened(0,x) >= s.distance) candidates.push_back({x,s.shortened(0,x) - s.distance});
        extend(w, candidates, scores, 0);
    }
};

Rows parse(const std::string& field) {
    Rows result;
    std::istringstream input(field);
    while (input >> std::ws && !input.eof()) {
        int x;
        require(bool(input >> x), "invalid integer");
        result.push_back(x);
    }
    return result;
}

void verify(int b, int t, int d, int n, int r, std::istream& data) {
    Search search(b,t,d,n,r);
    std::map<int,int> census;
    std::string line;
    while (std::getline(data,line)) {
        auto sep = line.find('|');
        require(sep != std::string::npos, "missing separator");
        Rows w = parse(line.substr(0,sep)), extra = parse(line.substr(sep+1));
        search.certificate(w,extra);
        ++census[extra.size()];
    }
    require(data.eof(), "input error");
    // Separate searches have private state, including all orbit tables.
    // The full-size representatives and their labels are identical.
    int parts = d == 8 ? 3 : 1;
    std::vector<std::future<Search::Coverage>> jobs;
    for (int i = 0; i < parts; ++i) {
        jobs.push_back(std::async(std::launch::async, [&, i] {
            Search local = search;
            local.part = i;
            local.parts = parts;
            local.exhaust();
            return std::move(local.coverage);
        }));
    }
    int leaves = 0;
    std::vector<bool> seen(search.coverage.seen.size());
    for (auto& job : jobs) {
        auto result = job.get();
        leaves += result.leaves;
        for (unsigned j = 0; j < seen.size(); ++j) seen[j] = seen[j] || result.seen[j];
    }
    for (bool used : seen) require(used, "unused base orbit");
    std::cout << "NoCompletion " << b+1 << ' ' << t << ' ' << d << ' ' << n << ' ' << r
              << " verified. Leaves " << leaves << ". Maximum sizes and orbit counts";
    for (auto [size,num] : census) std::cout << ' ' << size << '=' << num;
    std::cout << '\n';
}
} // namespace mixed
