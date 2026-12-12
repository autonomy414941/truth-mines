#include "completion.hpp"
#include <random>
#include <set>

using namespace mixed;

int direct(const Space& s, int x, int y) {
    int result = 0;
    for (int j = 0; j < s.b+s.t; ++j) {
        int q = j < s.b ? 2 : 3;
        result += x % q != y % q;
        x /= q;
        y /= q;
    }
    return result + (x != y);
}

void test_candidates() {
    Space s(5,6,7);
    require(s.volume % 64 == 32, "expected a partial block");
    for (Rows base : {Rows{0}, Rows{0,10399,16828,7258,5749,1679,12048,13990,15369,18563}}) {
        Rows actual = s.candidates(base), expected;
        std::sort(actual.begin(), actual.end());
        for (int x = 0; x < 2*s.volume; ++x)
            if (std::all_of(base.begin(), base.end(), [&](int y) {
                    return direct(s,x,y) >= s.distance;
                })) expected.push_back(x);
        require(actual == expected, "candidate list differs from full scan");
        if (base.size() == 1) require(actual.back() == 2*s.volume-1, "missing final word");
    }
}

void test_clique() {
    Space s(3,2,3);
    for (int n : {63,64,65,128,129,522}) {
        Rows vertices(n, 0);
        vertices.back() = 7;
        Graph g(s,vertices);
        require(g.clique(g.all,g.blocks,2), "missing edge at last vertex");
        require(!g.clique(g.all,g.blocks,3), "false triangle");
    }
    std::mt19937 rng(42);
    for (int trial = 0; trial < 100; ++trial) {
        Rows vertices(12);
        for (int& x : vertices) x = rng() % (2*s.volume);
        int best = 0;
        for (unsigned set = 1; set < (1u << vertices.size()); ++set) {
            if (std::popcount(set) <= best) continue;
            bool ok = true;
            for (unsigned i = 0; i < vertices.size() && ok; ++i) {
                if (!(set >> i & 1)) continue;
                for (unsigned j = 0; j < i; ++j)
                    if ((set >> j & 1) && direct(s,vertices[i],vertices[j]) < s.distance)
                        ok = false;
            }
            if (ok) best = std::popcount(set);
        }
        Graph g(s,vertices);
        require(g.clique(g.all,g.blocks,best), "missed clique");
        require(!g.clique(g.all,g.blocks,best+1), "spurious clique");
    }
}

// Enumerate all subsets and all row orders independently of deletion,
// signature buckets and the recursive permutation search.
void test_cover(Search search) {
    const Space& s = search.s;
    std::set<Rows> forms;
    for (unsigned set = 0; set < (1u << s.volume); ++set) {
        if (std::popcount(set) != search.n) continue;
        Rows w;
        bool ok = true;
        for (int x = 0; x < s.volume; ++x) {
            if (!(set >> x & 1)) continue;
            for (int y : w) if (direct(s,x,y) < s.distance) ok = false;
            w.push_back(x);
        }
        if (!ok) continue;
        Rows best = s.columns(w);
        while (std::next_permutation(w.begin(),w.end()))
            best = std::min(best,s.columns(w));
        if (!forms.insert(best).second) continue;
        Base base(s,w);
        base.label = search.coverage.seen.size();
        search.coverage.seen.push_back(false);
        search.orbits[base.index()].push_back(base);
    }
    require(!forms.empty(), "empty test case");
    search.exhaust();
    for (bool hit : search.coverage.seen) require(hit, "missing orbit");
}

int main() {
    test_candidates();
    test_clique();
    test_cover(Search(2,1,1,7,2));
    test_cover(Search(4,0,2,7,2));
}
