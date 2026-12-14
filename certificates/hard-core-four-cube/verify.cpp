// Exact check of Majorant torus.transfer 5027694421.
// A 4-cycle in Gray order is Q2, so the 4 x 4 x 4 torus is Q6.
// The witness is specified by a short integer recurrence.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Half = std::uint32_t;
using Mask = std::uint64_t;
using Integer = __int128_t;
using Vector = std::vector<Integer>;
constexpr Mask labeled = 19768832143ULL;
constexpr int classes = 519195;
constexpr Integer capacity = 10000000000000LL;
constexpr Integer target = 5027694421LL;

void require(bool test, const char* message) {
    if (!test) throw std::runtime_error(message);
}

// Action of a Q5 isometry on a set, tabulated one byte at a time.
struct Action {
    Half table[4][256]{};
    void send(int from, int to) {
        for (int b = 0; b < 256; ++b)
            if ((b >> (from % 8)) & 1) table[from/8][b] |= Half{1} << to;
    }
    Half operator()(Half a) const {
        return table[0][a & 255] | table[1][(a >> 8) & 255] |
               table[2][(a >> 16) & 255] | table[3][a >> 24];
    }
};

struct Five {
    std::array<int, 65536> four;
    int count4 = 0;
    std::vector<int> pairIndex, orbit, orbitSize;
    std::vector<Half> sets, reps;
    std::vector<Action> inverse;
    // transports[i] lists all g with g(rep of sets[i]) = sets[i].
    std::vector<std::vector<int>> transports;

    int index(Half a) const {
        int i = four[a & 65535], j = four[a >> 16];
        require(i >= 0 && j >= 0, "invalid four-cube section");
        int k = pairIndex[i*count4 + j];
        require(k >= 0, "invalid five-cube section");
        return k;
    }

    Five() {
        four.fill(-1);
        std::vector<Half> halves;
        for (Half a = 0; a < 65536; ++a) {
            bool ok = true;
            for (Half s = a; s; s &= s-1)
                for (int j = 0; j < 4; ++j)
                    if ((a >> (std::countr_zero(s) ^ (1 << j))) & 1) ok = false;
            if (ok) {
                four[a] = count4++;
                halves.push_back(a);
            }
        }
        require(count4 == 743, "wrong four-cube count");
        pairIndex.assign(count4*count4, -1);
        for (Half a : halves) for (Half b : halves) if (!(a & b)) {
            pairIndex[four[a]*count4 + four[b]] = sets.size();
            sets.push_back(a | (b << 16));
        }
        require(sets.size() == 254475, "wrong five-cube count");

        std::vector<Action> forward;
        std::array<int, 5> p{0,1,2,3,4};
        do {
            for (int flip = 0; flip < 32; ++flip) {
                Action g, h;
                for (int v = 0; v < 32; ++v) {
                    int w = flip;
                    for (int j = 0; j < 5; ++j)
                        if ((v >> j) & 1) w ^= 1 << p[j];
                    g.send(v,w);
                    h.send(w,v);
                }
                forward.push_back(g);
                inverse.push_back(h);
            }
        } while (std::next_permutation(p.begin(), p.end()));

        orbit.assign(sets.size(), -1);
        transports.resize(sets.size());
        for (unsigned i = 0; i < sets.size(); ++i) if (orbit[i] < 0) {
            int k = reps.size();
            reps.push_back(sets[i]);
            orbitSize.push_back(0);
            for (unsigned j = 0; j < forward.size(); ++j) {
                int t = index(forward[j](sets[i]));
                require(inverse[j](sets[t]) == sets[i], "inverse action mismatch");
                if (orbit[t] < 0) ++orbitSize[k];
                else require(orbit[t] == k, "five-cube collision");
                orbit[t] = k;
                transports[t].push_back(j);
            }
        }
        require(reps.size() == 288, "wrong five-cube orbit count");
        for (auto& t : transports) require(!t.empty(), "missing five-cube transport");
    }
};

// Delete coordinate j from all vertices having bit j equal to value.
Half face(Mask x, int j, int value) {
    Half y = 0;
    for (int i = 0; i < 32; ++i) {
        int v = (i & ((1 << j)-1)) | ((i >> j) << (j+1)) | (value << j);
        if ((x >> v) & 1) y |= Half{1} << i;
    }
    return y;
}

struct Six {
    Five five;
    // One row per Q5 orbit in the first half, one column per *labeled*
    // independent set in the second half after moving along with the first.
    std::vector<std::vector<int>> pairs;
    std::vector<Mask> reps, sizes;

    int orbit(Mask x) const {
        int i = five.index(Half(x));
        int g = five.transports[i].front();
        int t = five.index(five.inverse[g](Half(x >> 32)));
        int k = pairs[five.orbit[i]][t];
        require(k >= 0 && k < classes, "missing six-cube index");
        return k;
    }

    // Fixing the oriented last axis leaves exactly the simultaneous Q5
    // action. Try all 12 oriented axes and all normalizations of the first face.
    void registerOrbit(Mask x, int k) {
        for (int j = 0; j < 6; ++j) {
            Half left = face(x,j,0), right = face(x,j,1);
            for (int side = 0; side < 2; ++side) {
                int i = five.index(left);
                for (int g : five.transports[i]) {
                    int t = five.index(five.inverse[g](right));
                    int& slot = pairs[five.orbit[i]][t];
                    require(slot < 0 || slot == k, "six-cube collision");
                    slot = k;
                }
                std::swap(left,right);
            }
        }
    }

    Six() : pairs(five.reps.size(), std::vector<int>(five.sets.size(), -1)) {
        for (unsigned i = 0; i < five.reps.size(); ++i) {
            Half a = five.reps[i];
            for (unsigned t = 0; t < five.sets.size(); ++t) {
                Half b = five.sets[t];
                int& k = pairs[i][t];
                if (a & b) {
                    require(k < 0, "incompatible halves");
                    continue;
                }
                if (k < 0) {
                    int fresh = reps.size();
                    Mask x = a | (Mask(b) << 32);
                    reps.push_back(x);
                    sizes.push_back(0);
                    registerOrbit(x, fresh);
                    require(k == fresh, "missing identity transport");
                }
                // For each possible labeled left half, a fixed transport
                // bijects the columns with all possible right halves.
                sizes[k] += five.orbitSize[i];
            }
        }
        require(reps.size() == classes, "wrong six-cube orbit count");
        require(std::accumulate(sizes.begin(), sizes.end(), Mask{0}) == labeled,
                "wrong labeled count");
        for (Mask size : sizes)
            require(size > 0 && 46080 % size == 0, "invalid six-cube orbit size");

        std::vector<int> order(classes), rank(classes);
        std::iota(order.begin(), order.end(), 0);
        std::stable_sort(order.begin(), order.end(), [&](int i, int j) {
            return std::popcount(reps[i]) < std::popcount(reps[j]);
        });
        auto oldReps = reps, oldSizes = sizes;
        for (int i = 0; i < classes; ++i) {
            rank[order[i]] = i;
            reps[i] = oldReps[order[i]];
            sizes[i] = oldSizes[order[i]];
        }
        for (auto& row : pairs) for (int& k : row) if (k >= 0) k = rank[k];
    }
};

struct Covers {
    std::vector<int> offset{0}, dest;
    void finish() { offset.push_back(dest.size()); }
};

struct Transfer {
    Covers up, down;
    std::vector<Mask> sizes;
    std::array<int, 34> start{};

    Transfer() {
        Six six;
        sizes = six.sizes;
        Mask adjacent[64]{};
        for (int v = 0; v < 64; ++v)
            for (int j = 0; j < 6; ++j) adjacent[v] |= Mask{1} << (v ^ (1 << j));
        for (int i = 0; i < classes; ++i) {
            Mask x = six.reps[i];
            require(six.orbit(x) == i && std::popcount(x) <= 32, "invalid representative");
            ++start[std::popcount(x)+1];
            Mask available = ~x;
            // Keep repetitions. The sum is over vertices, not destination orbits.
            for (Mask s = x; s; s &= s-1) {
                int v = std::countr_zero(s);
                require(!(adjacent[v] & x), "non-independent representative");
                available &= ~adjacent[v];
                down.dest.push_back(six.orbit(x ^ (Mask{1} << v)));
            }
            for (Mask s = available; s; s &= s-1) up.dest.push_back(six.orbit(x | (s & -s)));
            down.finish();
            up.finish();
        }
        std::partial_sum(start.begin(), start.end(), start.begin());
        require(start[1] == 1 && start[32] == classes-1, "wrong extreme ranks");
        require(up.dest.size() == 7405537 && down.dest.size() == 7404916, "wrong cover counts");
    }

    // At depth r the scratch array sums weights exactly r levels away.
    // The scan order keeps neighboring entries at depth r-1 until used.
    void zeta(Vector& total, const Covers& cover, bool adding) const {
        Vector level = total;
        // A maximum independent set has 32 vertices by a perfect matching.
        for (int r = 1; r <= 32; ++r) {
            int begin = adding ? 0 : classes-1;
            int stop = adding ? start[33-r] : start[r]-1;
            for (int i = begin; i != stop; i += adding ? 1 : -1) {
                Integer sum = 0;
                for (int k = cover.offset[i]; k < cover.offset[i+1]; ++k)
                    sum += level[cover.dest[k]];
                Integer value = sum / r;
                require(value*r == sum, "nonintegral cover sum");
                // Each input is bounded by 2^112, each row has at most 64
                // terms. The sum, quotient check and addition fit in 128 bits.
                constexpr Integer limit = Integer{1} << 112;
                require(-limit <= value && value <= limit, "level out of range");
                level[i] = value;
                total[i] += value;
                require(-limit <= total[i] && total[i] <= limit, "zeta out of range");
            }
        }
    }

    Vector apply(const Vector& v) const {
        Vector w = v;
        zeta(w, up, true);
        for (int r = 1; r <= 31; r += 2)
            for (int i = start[r]; i < start[r+1]; ++i) w[i] = -w[i];
        zeta(w, down, false);
        // The empty-set row independently sums the given weights on all
        // labeled sets, using the orbit multiplicities from the two halves.
        Integer sum = 0;
        for (int i = 0; i < classes; ++i) sum += sizes[i]*v[i];
        require(w[0] == sum, "empty row mismatch");
        for (Integer x : w) require(0 < x && x <= sum, "invalid transfer entry");
        return w;
    }
};

void verify(const char* path) {
    int steps;
    std::int64_t scale, bound;
    std::ifstream input(path);
    std::string extra;
    require((input >> steps >> scale >> bound) && !(input >> extra) && input.eof(),
            "invalid witness recipe");
    require(0 <= steps && steps <= 32, "invalid step count");
    require(0 < scale && scale <= capacity, "invalid scale");
    require(0 < bound && bound <= target, "invalid transfer bound");
    Transfer matrix;
    Vector v(classes, 1);
    for (int t = 0; t <= steps; ++t) {
        for (Integer x : v) require(0 < x && x <= scale, "invalid witness entry");
        auto w = matrix.apply(v);
        if (t == 0) {
            require(w[0] == labeled, "initial empty row");
            require(w.back() == (Integer{1} << 32), "initial parity row");
        }
        for (int i = 0; i < classes; ++i) {
            if (t == steps) {
                require(w[i] <= bound*v[i], "transfer inequality failed");
            } else {
                // w[i] <= w[0] <= labeled * scale. The numerator is < 2^122.
                v[i] = (scale*w[i] + w[0]-1) / w[0];
            }
        }
    }
    std::cout << "Verified a positive integer majorant at " << bound << " for "
              << classes << " orbits of " << labeled << " independent sets.\n";
}
} // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 2, "expected one witness file");
        verify(argv[1]);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
