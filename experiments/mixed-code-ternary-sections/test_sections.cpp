#include "triples.hpp"
#include <random>
#include <set>

using namespace sections;

using Small = Neighbors<3>;
using Set = Small::Set;

void put(Set& x, int i) { x[i/64] |= Block(1) << (i%64); }

template<class Work>
bool rejects(Work work, const std::string& message) {
    try { work(); }
    catch (const std::runtime_error& e) { return e.what() == message; }
    return false;
}

// A direct digit oracle, independent of the one-hot distance computation.
int distance(int x, int y) {
    int d = 0;
    for (int q : {2,2,2,3,3,3,2}) {
        d += (x % q != y % q);
        x /= q;
        y /= q;
    }
    return d;
}

// Check the product construction on the entire alphabet, including
// the normalization masks used in the deletion search.
void wordTables() {
    for (int b : {1,2}) {
        Space s = nineTrits(b);
        require(s.volume == (1 << b)*19683 && s.t == 9, "bad volume");
        for (int x = 0; x < s.volume; ++x) {
            int y = x, prev = 0, packed = 0;
            unsigned descent = 0, twos = 0;
            for (int j = 0; j < b+9; ++j) {
                int q = j < b ? 2 : 3;
                int digit = y % q;
                y /= q;
                require(s.symbols[x][j] == digit, "bad digit");
                if (digit < prev) descent |= 1u << j;
                if (digit == 2) twos |= 1u << j;
                if (j >= b) packed |= 1 << (3*(b+8-j) + digit);
                prev = digit;
            }
            require(s.trits[x] == packed && s.descent[x] == descent && s.twos[x] == twos,
                    "bad word tables");
        }
    }
}

template<int N, int K>
void subsets(const Small& g, const Rows& v, int d) {
    std::set<unsigned> expected, found;
    for (unsigned mask = 0; mask < (1u << v.size()); ++mask) {
        if (std::popcount(mask) != N) continue;
        bool ok = true;
        for (unsigned i = 0; i < v.size(); ++i) if ((mask >> i) & 1)
            for (unsigned j = 0; j < i; ++j) if ((mask >> j) & 1)
                if (distance(v[i], v[j]) < d) ok = false;
        if (ok) expected.insert(mask);
    }
    g.enumerate<N,K>([&](const auto& rows) {
        unsigned mask = 0;
        for (int i : rows) mask |= 1u << i;
        require(found.insert(mask).second, "repeated clique");
    });
    require(found == expected, "wrong clique list");
}

// Assign each vertex to neither, the first, or the second section.
int brutePair(const Rows& v, int d) {
    int best = 0;
    Rows labels;
    auto visit = [&](auto& self, int n) -> void {
        unsigned i = labels.size();
        if (i == v.size()) {
            best = std::max(best,n);
            return;
        }
        for (int a : {0,1,2}) {
            bool ok = true;
            if (a) for (unsigned j = 0; j < i; ++j)
                if (labels[j] && distance(v[i],v[j]) + (a != labels[j]) < d) ok = false;
            if (ok) {
                labels.push_back(a);
                self(self, n + (a != 0));
                labels.pop_back();
            }
        }
    };
    visit(visit, 0);
    return best;
}

void smallSpaces() {
    std::mt19937 rng(7);
    for (int d : {2,3,4}) {
        Space s(3,3,d);
        for (int round = 0; round < 20; ++round) {
            Rows v;
            while (v.size() < 12) {
                int x = rng() % (2*s.volume);
                if (std::find(v.begin(),v.end(),x) == v.end()) v.push_back(x);
            }
            Small binary(s,v,false);
            subsets<9,5>(binary,v,d);
            for (int& x : v) x %= s.volume;
            Small ternary(s,v,true);
            subsets<6,3>(ternary,v,d);
            v.resize(8);
            int best = brutePair(v,d);
            Small g(s,v,true);
            Triples t{g};
            require(t.pair(g.all,g.all,0,best), "missed pair");
            require(!t.pair(g.all,g.all,0,best+1), "spurious pair");
        }
    }
}

// Plant two disjoint cliques with complete cross adjacency at indices
// straddling several block boundaries, including a partial last block.
void planted(int a, int b, const std::string& error) {
    Space s(3,3,3);
    int index[] = {0,1,5,63,64,127,129,2,3,62,65,66,128};
    Small g(s,Rows(130,0),true);
    g.zero = g.one = {};
    for (int i = 0; i < a+b; ++i) {
        int x = index[i];
        put(i%2 ? g.one : g.zero, x);
        for (int j = 0; j < a+b; ++j) if (i != j) {
            put(g.across[x], index[j]);
            if ((i < a) == (j < a)) put(g.within[x], index[j]);
        }
    }
    Triples t{g};
    long long six = 0, seven = 0;
    if (error.empty()) {
        t.checkSeven(six,seven);
        require(six == 7 && seven == 1, "wrong boundary counts");
    } else {
        require(rejects([&] { t.checkSeven(six,seven); }, error), "missed triple");
    }
    Set same{}, other{};
    put(same, index[0]);
    put(other, index[a-1]);
    long long tested = 0;
    t.checkLarge(same,other,3,tested);
    require(tested == 2, "wrong first-section count");
    require(rejects([&] { t.checkLarge(same,other,2,tested); },
                    "found completion of large section"), "missed first-section extension");
}

int main() {
    wordTables();
    smallSpaces();
    planted(7,0,"");
    planted(6,6,"found 7+6+6");
    planted(7,5,"found 7+7+5");
}
