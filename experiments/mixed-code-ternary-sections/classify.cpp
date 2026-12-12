#include "triples.hpp"
#include <atomic>

using namespace sections;

// The catalogue uses two low bits followed by nine base-three digits.
// Check each optimum and witnesses for adding either a bit or a trit.
std::vector<Base> catalogue(const Space& s, std::istream& input) {
    std::vector<Base> result;
    std::string line;
    std::map<int,int> sizes;
    while (std::getline(input, line)) {
        std::istringstream fields(line);
        Matrix groups;
        std::string field;
        while (std::getline(fields, field, '|')) groups.push_back(parse(field));
        require(groups.size() == 4, "expected four groups");
        const auto& code = groups[0];
        int total = groups[2].size() + groups[3].size();
        require(code.size() == 19 && groups[1].size() == 8 && 11 <= total && total <= 13,
                "wrong witness size");
        ++sizes[total];
        for (const Rows& group : groups) {
            for (int x : group) require(0 <= x && x < s.volume, "invalid witness word");
            for (unsigned i = 0; i < group.size(); ++i)
                for (unsigned j = 0; j < i; ++j)
                    require(s.shortened(group[i], group[j]) >= 7, "bad internal distance");
        }
        auto cross = [&](const Rows& a, const Rows& b) {
            for (int x : a) for (int y : b)
                require(s.shortened(x,y) >= 6, "bad cross distance");
        };
        cross(code, groups[1]);
        cross(code, groups[2]);
        cross(code, groups[3]);
        cross(groups[2], groups[3]);

        // Same-side candidates would extend the code to twenty. All
        // remaining candidates have the opposite distinguished bit.
        Rows v = s.candidates(code);
        for (int x : v) require(x >= s.volume, "twentieth word");
        Graph g(s,v);
        require(!g.clique(g.all, g.blocks, 9), "opposite section of nine");
        for (int& x : v) x -= s.volume;
        Neighbors<4> two(s,v,true);
        require(!Triples{two}.pair(two.all, two.all, 0, total+1), "larger pair");
        result.emplace_back(s,code);
    }
    require(input.eof() && result.size() == 14, "bad catalogue");
    require(sizes[11] == 5 && sizes[12] == 5 && sizes[13] == 4, "bad size distribution");
    return result;
}

void classify(std::istream& input, std::istream& codes) {
    Space full = nineTrits(2);
    auto reps = catalogue(full,codes);
    Space s = nineTrits(1);
    Cover search(s,10);
    Matrix bases = search.check(input);
    std::array<std::atomic<int>,14> hits{};
    parallel(bases, [&](const Rows& w) {
        Rows v = s.candidates(w);
        withGraph(s, v, false, [&](const auto& g) {
            g.template enumerate<9, 5>([&](const std::array<int, 9>& chosen) {
                Rows code;
                for (int x : w) code.push_back(2*x);
                // Move the distinguished bit from the quotient to bit zero.
                for (int i : chosen) code.push_back(2*(v[i]%s.volume) + v[i]/s.volume);
                Base b(full, code);
                for (unsigned j = 0; j < reps.size(); ++j) {
                    if (b.equivalent(full, reps[j])) {
                        ++hits[j];
                        return;
                    }
                }
                throw std::runtime_error("unclassified nineteen-word code");
            });
        });
    });
    int total = 0;
    for (const auto& h : hits) {
        require(h > 0, "unused code");
        total += h;
    }
    std::cout << "leaves " << search.leaves << " orbits " << bases.size()
              << " completions " << total << " classes " << reps.size() << '\n';
}

int main(int argc, char** argv) {
    try {
        require(argc == 2, "expected catalogue");
        std::ifstream codes(argv[1]);
        classify(std::cin, codes);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
