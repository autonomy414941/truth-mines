// Verify the orbit files by constructing bases in reverse deletion order.
#pragma once
#include "../mixed-code-row-deletion/completion.hpp"

namespace sections {
using namespace mixed;

// Form the product with one more ternary alphabet at a time. This extends
// the row deletion checker's word tables to nine trits (27 one-hot bits).
inline Space nineTrits(int b) {
    require(b == 1 || b == 2, "wrong bit count");
    Space s(b, 6, 7);
    while (s.t < 9) {
        int j = b + s.t;
        s.symbols.resize(3*s.volume);
        s.descent.resize(3*s.volume);
        s.twos.resize(3*s.volume);
        s.trits.resize(3*s.volume);
        for (int x = 0; x < s.volume; ++x) {
            for (int a = 2; a >= 0; --a) {
                // Update the old word (a = 0) last.
                int y = x + a*s.volume;
                s.symbols[y] = s.symbols[x];
                s.symbols[y][j] = a;
                s.trits[y] = 8*s.trits[x] + (1 << a);
                s.descent[y] = s.descent[x] | (unsigned(a < s.symbols[x][j-1]) << j);
                s.twos[y] = s.twos[x] | (unsigned(a == 2) << j);
            }
        }
        ++s.t;
        s.volume *= 3;
    }
    return s;
}

struct Cover {
    const Space& s;
    int n, slack;
    std::map<Matrix, std::vector<Base>> orbits;
    std::vector<bool> seen;
    int leaves = 0;

    Cover(const Space& space, int size) : s(space), n(size) {
        require(7 <= n && n <= 10, "bad base size");
        slack = s.b*(n*n/4) + s.t*(n*n/3) - s.distance*n*(n-1)/2;
        require(slack >= 0, "negative excess budget");
    }

    // At full size require a match to a certificate. On shorter prefixes
    // retain only one representative through size six.
    bool visit(const Rows& w, bool registering) {
        if (!registering && int(w.size()) == n) ++leaves;
        if (w.size() > 6 && int(w.size()) < n) return true;
        Base base(s,w);
        auto& bucket = orbits[base.index()];
        for (const Base& old : bucket) {
            if (base.equivalent(s,old)) {
                require(!registering, "duplicate base orbit");
                if (old.label >= 0) seen.at(old.label) = true;
                return false;
            }
        }
        if (registering) {
            base.label = seen.size();
            seen.push_back(false);
        } else {
            require(int(w.size()) < n, "missing base orbit");
        }
        bucket.push_back(std::move(base));
        return true;
    }

    // Maximum incident excess, breaking ties by the ternary histogram.
    // Including the row itself adds the same constant to every histogram.
    std::pair<int,Block> score(const Rows& w, int x) const {
        int cost = 0;
        Block histogram = 0;
        for (int y : w) {
            if (x != y) cost += s.shortened(x,y) - s.distance;
            histogram += Block(1) << (4*s.ternary(x,y));
        }
        return {cost, histogram};
    }

    // Each candidate carries its cumulative excess against the prefix.
    using Candidates = std::vector<std::pair<int,int>>;

    void extend(Rows& w, const Candidates& available, int used) {
        int k = w.size();
        unsigned equal = 0, zero = 0;
        for (int j = 0; j < s.b+s.t; ++j) {
            if (j && j != s.b && std::all_of(w.begin(), w.end(), [&](int x) {
                    return s.symbols[x][j-1] == s.symbols[x][j];
                })) equal |= 1u << j;
            if (j >= s.b && std::all_of(w.begin(), w.end(), [&](int x) {
                    return s.symbols[x][j] == 0;
                })) zero |= 1u << j;
        }
        for (auto [x,cost] : available) {
            if ((used + cost)*n*(n-1) > slack*k*(k+1)) continue;
            if ((equal & s.descent[x]) || (zero & s.twos[x])) continue;
            w.push_back(x);
            auto newest = score(w,x);
            if (std::none_of(w.begin(), w.end()-1, [&](int y) { return score(w,y) > newest; })
                    && visit(w,false)) {
                Candidates next;
                for (auto [y,prior] : available) {
                    int e = s.shortened(x,y) - s.distance;
                    if (e >= 0 && used + cost + prior + e <= slack)
                        next.emplace_back(y,prior+e);
                }
                if (int(next.size()) >= n-k-1) extend(w,next,used+cost);
            }
            w.pop_back();
        }
    }

    Matrix check(std::istream& input) {
        Matrix bases;
        std::string line;
        while (std::getline(input, line)) {
            Rows w = parse(line);
            require(int(w.size()) == n, "bad row count");
            for (int x : w) require(0 <= x && x < s.volume, "base out of range");
            for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j)
                require(s.shortened(w[i],w[j]) >= s.distance, "bad witness distance");
            visit(w,true);
            bases.push_back(std::move(w));
        }
        require(input.eof(), "base file error");
        Rows w{0};
        Candidates available;
        for (int x = 0; x < s.volume; ++x) {
            int e = s.shortened(0,x) - s.distance;
            if (e >= 0) available.emplace_back(x,e);
        }
        extend(w,available,0);
        for (bool hit : seen) require(hit, "unused representative");
        return bases;
    }
};
} // namespace sections
