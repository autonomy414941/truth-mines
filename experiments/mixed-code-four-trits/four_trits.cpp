// Check NoCompletion 9 4 7 11 8, caching equal sets of eleven rows
// before looking up their isometry classes.
#include "../mixed-code-row-deletion/completion.hpp"
#include <set>

using namespace mixed;

struct FourTrits : Search {
    std::set<Rows> bases;
    int leaves = 0;

    FourTrits() : Search(8,4,7,11,8) {}

    // Fix the order of the rows. The new digit must preserve sorted
    // columns and the order of first appearances in each column.
    bool normalized(const Rows& w, int x) const {
        for (int j = 0; j < s.b+s.t; ++j) {
            if (s.symbols[x][j] == 2 && std::all_of(w.begin(), w.end(),
                    [&](int y) { return s.symbols[y][j] == 0; })) return false;
            if (j > 0 && j != s.b && s.symbols[x][j-1] > s.symbols[x][j] &&
                std::all_of(w.begin(), w.end(),
                    [&](int y) { return s.symbols[y][j-1] == s.symbols[y][j]; })) return false;
        }
        return true;
    }

    void generate(Rows& w, const Rows& available, int used) {
        const int k = w.size();
        if (k == n) {
            ++leaves;
            Rows key = w;
            std::sort(key.begin(),key.end());
            if (bases.insert(key).second) visit(w);
            return;
        }
        // Recompute the incident excesses in the current prefix.
        Rows scores;
        for (int y : w) {
            int sum = 0;
            for (int z : w) if (y != z) sum += s.shortened(y,z) - s.distance;
            scores.push_back(sum);
        }
        for (int x : available) {
            int cost = 0;
            for (int y : w) cost += s.shortened(x,y) - s.distance;
            if ((used + cost)*n*(n-1) > slack*k*(k+1) || !normalized(w,x)) continue;
            bool maximal = true;
            for (int i = 0; i < k; ++i) {
                int score = scores[i] + s.shortened(x,w[i]) - s.distance;
                if (score > cost || (score == cost && tie(w,x,w[i]) > tie(w,x,x))) {
                    maximal = false;
                    break;
                }
            }
            if (!maximal) continue;
            w.push_back(x);
            if (k+1 > 6 || visit(w)) {
                Rows next;
                if (k+1 < n) {
                    for (int y : available)
                        if (s.shortened(x,y) >= s.distance) next.push_back(y);
                }
                generate(w,next,used+cost);
            }
            w.pop_back();
        }
    }

    void check(std::istream& input) {
        std::map<int,int> census;
        std::string line;
        while (std::getline(input,line)) {
            auto sep = line.find('|');
            require(sep != std::string::npos, "missing separator");
            Rows extra = parse(line.substr(sep+1));
            certificate(parse(line.substr(0,sep)),extra);
            ++census[extra.size()];
        }
        require(input.eof(), "input error");
        Rows w{0}, available;
        for (int x = 0; x < s.volume; ++x)
            if (s.shortened(0,x) >= s.distance) available.push_back(x);
        generate(w,available,0);
        for (bool seen : coverage.seen) require(seen, "unused representative");
        std::cout << "NoCompletion 9 4 7 11 8 verified. Leaves " << leaves
                  << ". Distinct sets " << bases.size() << ". Maximum sizes and orbit counts";
        for (auto [size,num] : census) std::cout << ' ' << size << '=' << num;
        std::cout << '\n';
    }
};

int main() {
    try {
        FourTrits().check(std::cin);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
