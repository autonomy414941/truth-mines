#include "triples.hpp"
#include <atomic>

using namespace sections;

int excess(const Space& s, const Rows& w) {
    int e = 0;
    for (int x : w) for (int y : w) if (x < y) e += s.shortened(x,y) - s.distance;
    return e;
}

void verify(const std::string& part, std::istream& data) {
    bool large = part == "large";
    Space s(9,3,7);
    Cover search(s,large ? 8 : 7);
    Matrix bases = search.check(data);
    std::atomic<long long> first{}, second{}, used{};
    parallel(bases, [&](const Rows& w) {
        if (!large) {
            int e = excess(s, w);
            std::string group = e >= 8 ? "high" : e == 7 ? "middle" : "low";
            if (group != part) return;
        }
        ++used;
        Rows v;
        for (int x : s.candidates(w)) if (x >= s.volume) v.push_back(x - s.volume);
        long long a = 0, b = 0;
        withGraph(s, v, true, [&](const auto& g) {
            Triples t{g};
            if (large) {
                auto same = g.all;
                for (unsigned i = 0; i < v.size(); ++i)
                    for (int x : w) if (s.shortened(x, v[i]) < 7)
                        same[i/64] &= ~(Block(1) << (i%64));
                t.checkLarge(same, g.all, 11, a);
            } else {
                t.checkSeven(a, b);
            }
        });
        first += a;
        second += b;
    });
    require(used > 0, "empty part");
    std::cout << part << " leaves " << search.leaves << " orbits " << bases.size()
              << " tested " << used << " counts " << first << ' ' << second << '\n';
}

int main(int argc, char** argv) {
    try {
        require(argc == 2, "expected part");
        verify(argv[1], std::cin);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
