// Exhaust the fully symmetric configurations missing at most one positive radius.
// See README.md for the orbit reduction and the completeness argument.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

namespace {
constexpr int limit = 32;
constexpr int capacity = limit * (limit + 3) / 2;
using Radii = std::uint64_t;
using Word = std::uint64_t;
constexpr int width = (capacity + 63) / 64;
struct Orbits {
    std::array<Word, width> words{};
    void insert(int i) { words[i / 64] |= Word{1} << (i % 64); }
    void remove(const Orbits& other) {
        for (int i = 0; i < width; ++i) words[i] &= ~other.words[i];
    }
    int intersectionSize(const Orbits& other) const {
        int n = 0;
        for (int i = 0; i < width; ++i) n += std::popcount(words[i] & other.words[i]);
        return n;
    }
};

constexpr Radii bit(int a) { return Radii{1} << a; }

// Each noncentral orbit has one representative (a,b), a >= b >= 0.
int orbit(int x, int y) {
    int a = std::max(std::abs(x), std::abs(y));
    int b = std::min(std::abs(x), std::abs(y));
    return a * (a + 1) / 2 - 1 + b;
}
Radii support[capacity];
Orbits incident[limit + 1];
Orbits impossible, incompatible[capacity], completes[capacity][capacity];
std::pair<int, int> representative[capacity];

void recordTriple(int i, int j, int k) {
    if (i == j && j == k) {
        impossible.insert(i);
    } else if (i == j || j == k || i == k) {
        int other = i == j ? k : j;
        incompatible[i].insert(other);
        incompatible[other].insert(i);
    } else {
        for (int r = 0; r < 3; ++r) {
            completes[i][j].insert(k);
            completes[j][i].insert(k);
            std::swap(i, j);
            std::swap(j, k);
        }
    }
}

bool inside(int x, int y) {
    return std::abs(x) <= limit && std::abs(y) <= limit;
}

// Walk every maximal lattice line in the largest board, keeping multiplicities
// of orbit indices. Restrictions to concentric subboards use the same triples.
void prepare() {
    for (int a = 1; a <= limit; ++a) {
        for (int b = 0; b <= a; ++b) {
            int i = orbit(a, b);
            support[i] = bit(a) | (b ? bit(b) : 0);
            incident[a].insert(i);
            if (b) incident[b].insert(i);
            representative[i] = {a, b};
        }
    }
    // Orbits meeting the same positive radius cannot coexist.
    for (int i = 0; i < capacity; ++i)
        for (int j = 0; j < capacity; ++j)
            if (support[i] & support[j]) incompatible[i].insert(j);

    for (int dx = 0; dx <= limit; ++dx) {
        for (int dy = -limit; dy <= limit; ++dy) {
            if ((dx == 0 && dy <= 0) || std::gcd(dx, dy) != 1) continue;
            for (int x = -limit; x <= limit - 2*dx; ++x) {
                for (int y = -limit; y <= limit; ++y) {
                    if (!inside(x + 2*dx, y + 2*dy) || inside(x - dx, y - dy)) continue;
                    int line[2*limit + 1], n = 0;
                    for (int u = x, v = y; inside(u, v); u += dx, v += dy) {
                        if (u || v) line[n++] = orbit(u, v);
                    }
                    for (int i = 0; i < n; ++i)
                        for (int j = 0; j < i; ++j)
                            for (int k = 0; k < j; ++k)
                                recordTriple(line[i], line[j], line[k]);
                }
            }
        }
    }
}

using Cover = std::vector<std::pair<int, int>>;

struct Search {
    int chosen[limit];
    std::vector<Cover> results;

    void search(Radii remaining, const Orbits& available, int skips, int depth) {
        if (!remaining) {
            Cover result;
            for (int j = 0; j < depth; ++j) result.push_back(representative[chosen[j]]);
            std::sort(result.begin(), result.end());
            results.push_back(result);
            return;
        }
        int pivot = 0, smallest = capacity + 1;
        for (Radii bits = remaining; bits; bits &= bits - 1) {
            int a = std::countr_zero(bits);
            int count = available.intersectionSize(incident[a]);
            if (count < smallest) {
                pivot = a;
                smallest = count;
                if (!count) {
                    if (!skips) return;
                    break;
                }
            }
        }
        if (skips) {
            Orbits next = available;
            next.remove(incident[pivot]);
            search(remaining ^ bit(pivot), next, skips - 1, depth);
        }
        for (int w = 0; w < width; ++w) {
            Word options = available.words[w] & incident[pivot].words[w];
            for (; options; options &= options - 1) {
                int i = 64*w + std::countr_zero(options);
                Orbits next = available;
                next.remove(incompatible[i]);
                for (int j = 0; j < depth; ++j) next.remove(completes[i][chosen[j]]);
                chosen[depth] = i;
                search(remaining ^ support[i], next, skips, depth + 1);
            }
        }
    }

    // Fix the decision at radius 1 so the subtrees can be replayed separately.
    // The branch -1 omits this radius. Every other branch forces one orbit.
    void run(int m, int branch) {
        Orbits available;
        Radii radii = 0;
        for (int a = 1; a <= m; ++a) {
            radii |= bit(a);
            for (int b = 0; b <= a; ++b) available.insert(orbit(a, b));
        }
        available.remove(impossible);
        if (branch == -1) {
            available.remove(incident[1]);
            search(radii ^ bit(1), available, 0, 0);
        } else {
            int i = orbit(1, branch);
            if (!(available.words[i / 64] & (Word{1} << (i % 64)))) return;
            chosen[0] = i;
            available.remove(incompatible[i]);
            search(radii ^ support[i], available, 1, 1);
        }
    }
};
}  // namespace

int main() {
    prepare();
    int n;
    while (std::cin >> n) {
        if (n < 5 || n > 2 * limit + 1 || n % 2 == 0) return 1;
        int m = n / 2;
        std::vector<Search> jobs(m + 2);
        #pragma omp parallel for schedule(dynamic) num_threads(4)
        for (int branch = -1; branch <= m; ++branch)
            jobs[branch + 1].run(m, branch);
        std::cout << "order " << n << std::endl;
        for (const auto& job : jobs) {
            for (const Cover& cover : job.results) {
                for (auto [x, y] : cover) std::cout << ' ' << x << ',' << y;
                std::cout << '\n';
            }
        }
    }
}
