// Independent checks of representative covers and cliques of extensions.
#pragma once
#include "cover.hpp"
#include <fstream>

namespace sections {
using namespace mixed;

// For a deleted trit the vertices are residues, with two thresholds
// (within and across). For a deleted bit they already include its value,
// so the within graph tests full distance and suffices on its own.
template<int Blocks>
struct Neighbors {
    using Set = std::array<Block, Blocks>;
    Set all{}, zero{}, one{};
    std::vector<Set> within, across;

    Neighbors(const Space& s, const Rows& v, bool ternary)
        : within(v.size()), across(ternary ? v.size() : 0) {
        require(v.size() <= Blocks*64, "too many vertices");
        for (int i = 0; i < int(v.size()); ++i) {
            Block mask = Block(1) << (i%64);
            all[i/64] |= mask;
            (v[i]%2 ? one : zero)[i/64] |= mask;
            for (int j = 0; j < int(v.size()); ++j) {
                int d = ternary ? s.shortened(v[i], v[j]) : s.full(v[i], v[j]);
                within[i][j/64] |= Block(d >= s.distance) << (j%64);
                if (ternary) across[i][j/64] |= Block(d+1 >= s.distance) << (j%64);
            }
        }
    }

    static int count(const Set& x) {
        int n = 0;
        for (Block a : x) n += std::popcount(a);
        return n;
    }

    static Set meet(const Set& x, const Set& y) {
        Set z;
        for (int k = 0; k < Blocks; ++k) z[k] = x[k] & y[k];
        return z;
    }

    // Among Size vertices either at least Prefix lie in a chosen part,
    // or at least Size+1-Prefix lie outside. Take the first Prefix vertices
    // of the chosen part, then the rest in order from both parts together.
    template<int Size, int Prefix, class Visit>
    void enumerate(Visit visit) const {
        std::array<int, Size> chosen;
        select<Size, Prefix, 0>(zero, one, chosen, visit);
        select<Size, Size+1-Prefix, 0>(one, zero, chosen, visit);
    }

private:
    template<int Size, int Prefix, int K, class Visit>
    void select(Set x, const Set& y, std::array<int, Size>& chosen, Visit& visit) const {
        int left = count(x);
        for (int j = 0; j < Blocks; ++j) {
            while (x[j]) {
                if (left-- < (K < Prefix ? Prefix : Size) - K) return;
                int i = j*64 + std::countr_zero(x[j]);
                x[j] &= x[j]-1;
                chosen[K] = i;
                if constexpr (K+1 == Size) {
                    visit(chosen);
                } else {
                    Set a = meet(x, within[i]), b{};
                    if constexpr (K < Prefix) b = meet(y, within[i]);
                    if constexpr (K+1 == Prefix)
                        for (int l = 0; l < Blocks; ++l) a[l] |= b[l];
                    select<Size, Prefix, K+1>(a, b, chosen, visit);
                }
            }
        }
    }
};

// Fixed sizes keep the bitset operations small. Reject overflow before
// filling any set, even on a damaged certificate.
template<class Work>
void withGraph(const Space& s, const Rows& v, bool ternary, Work work) {
    if (v.size() <= 256) work(Neighbors<4>(s, v, ternary));
    else if (v.size() <= 384) work(Neighbors<6>(s, v, ternary));
    else if (v.size() <= 512) work(Neighbors<8>(s, v, ternary));
    else if (v.size() <= 640) work(Neighbors<10>(s, v, ternary));
    else work(Neighbors<13>(s, v, ternary));
}

template<class Work>
void parallel(const Matrix& bases, Work work) {
    std::vector<std::future<void>> jobs;
    for (int j = 0; j < 4; ++j)
        jobs.push_back(std::async(std::launch::async, [&, j] {
            for (unsigned i = j; i < bases.size(); i += 4) work(bases[i]);
        }));
    for (auto& job : jobs) job.get();
}
} // namespace sections
