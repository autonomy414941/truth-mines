#pragma once
#include "sections.hpp"

namespace sections {
// Count cliques of six and seven in the second section. For each,
// rule out the required third section in its common cross neighborhood.
template<int B>
struct Triples {
    using Graph = Neighbors<B>;
    using Set = typename Graph::Set;
    const Graph& g;

    bool clique(Set x, int need) const {
        int left = g.count(x);
        if (need <= 1) return left >= need;
        for (int j = 0; j < B; ++j) {
            while (x[j]) {
                if (left-- < need) return false;
                int i = 64*j + std::countr_zero(x[j]);
                x[j] &= x[j]-1;
                if (clique(g.meet(x, g.within[i]), need-1)) return true;
            }
        }
        return false;
    }

    void checkSeven(long long& six, long long& seven) const {
        g.template enumerate<6, 3>([&](const std::array<int, 6>& rows) {
            ++six;
            Set same = g.all, other = g.all;
            for (int i : rows) {
                same = g.meet(same, g.within[i]);
                other = g.meet(other, g.across[i]);
            }
            require(!clique(other, 6), "found 7+6+6");
            // Each seven-clique has exactly one largest vertex.
            int last = *std::max_element(rows.begin(), rows.end());
            for (int j = last/64; j < B; ++j) {
                for (Block u = same[j]; u; u &= u-1) {
                    int i = 64*j + std::countr_zero(u);
                    if (i <= last) continue;
                    ++seven;
                    require(!clique(g.meet(other, g.across[i]), 5), "found 7+7+5");
                }
            }
        });
    }

    // Two sections still to fill. Choose the larger one in increasing
    // order, testing the smaller whenever the size order permits it.
    bool pair(Set x, const Set& y, int chosen, int left) const {
        if (chosen >= left && clique(y, left)) return true;
        int available = g.count(x);
        for (int j = 0; j < B; ++j) {
            while (x[j]) {
                // Taking k more here leaves left-k for the other section.
                // Its size must be at most chosen+k, with k <= available.
                if (chosen + 2*available < left) return false;
                --available;
                int i = 64*j + std::countr_zero(x[j]);
                x[j] &= x[j]-1;
                if (pair(g.meet(x, g.within[i]), g.meet(y, g.across[i]),
                         chosen+1, left-1)) return true;
            }
        }
        return false;
    }

    // Extend the first section by an arbitrary clique, including the empty
    // clique. Both other sections must be cross-compatible with it.
    void checkLarge(Set same, const Set& other, int left, long long& tested) const {
        ++tested;
        require(!pair(other, other, 0, left), "found completion of large section");
        for (int j = 0; j < B; ++j) {
            while (same[j]) {
                int i = 64*j + std::countr_zero(same[j]);
                same[j] &= same[j]-1;
                checkLarge(g.meet(same, g.within[i]), g.meet(other, g.across[i]),
                           left-1, tested);
            }
        }
    }
};

template<int B>
Triples(const Neighbors<B>&) -> Triples<B>;

} // namespace sections
