// At least eight heavy rows. See support-links.md for the proof.
#include "support_links.hpp"

namespace links {

// Upper bounds on the mass of either side of a column. Of the seven-sets,
// at most one is light. Replacing a heavy by a light only lowers the bounds.
bool reaches_ten(int sixes, int sevens) {
    constexpr int doubled[] = {0, 7, 12, 18};
    return sevens >= 4 || 2 * sixes + doubled[sevens] >= 20;
}

// A plain fractional cover of the given rows by the thirteen labels.
bool covers(const Rows& rows, const Proposal& p) {
    check_signs(p, 13);
    for (int s : rows) {
        Int cost = 0;
        for (int j = 0; j < 13; ++j)
            if ((s >> j) & 1) cost += p.prices[j];
        if (cost < p.scale) return false;
    }
    return 11 * accumulate(p.prices.begin(), p.prices.end(), Int(0)) < 21 * p.scale;
}

struct Search {
    int six_count, seven_count;
    bool pair_of_size_two;
    array<unordered_set<string>, 6> seen;
    int families = 0, leaves = 0, priced = 0;
    Rows sixes, sevens;
    array<int, 13> a{}, b{};
    array<int, universe + 1> cost{};

    Search(int l, int h, bool pair) : six_count(l), seven_count(h), pair_of_size_two(pair) {}

    void check_columns() {
        ++leaves;
        for (int j = 0; j < 13; ++j)
            if (!reaches_ten(a[j], b[j]) ||
                !reaches_ten(six_count - a[j], seven_count - b[j])) return;
        ++priced;
        Rows rows = sixes;
        rows.insert(rows.end(), sevens.begin(), sevens.end());
        auto p = propose(13, rows.size(), [&](int i, int j) { return (rows[j] >> i) & 1; },
                         [](int) { return 11; });
        require(covers(rows, p), "unresolved family");
    }

    // Increasing subsequences of candidates sorted by mixed excess.
    void complete(const Rows& options, int left) {
        int need = seven_count - sevens.size(), count = options.size();
        if (!need) { check_columns(); return; }
        for (int i = 0; i + need <= count; ++i) {
            int s = options[i];
            if (cost[s] * need > left) break;
            Rows later;
            if (need > 1) {
                for (int j = i + 1; j < count; ++j) {
                    int t = options[j], pair = s & t;
                    if (cost[t] + cost[s] > left) break;
                    if (size_of(pair) < 3) continue;
                    auto hit = [pair](int u) { return pair & u; };
                    if (all_of(sixes.begin(), sixes.end(), hit) &&
                        all_of(sevens.begin(), sevens.end(), hit)) later.push_back(t);
                }
            }
            if (int(later.size()) + 1 < need) continue;
            sevens.push_back(s);
            for (int j = 0; j < 13; ++j) b[j] += (s >> j) & 1;
            complete(later, left - cost[s]);
            for (int j = 0; j < 13; ++j) b[j] -= (s >> j) & 1;
            sevens.pop_back();
        }
    }

    void choose_sixes(int left) {
        if (!seen[sixes.size()].insert(key(sixes)).second) return;
        if (int(sixes.size()) < six_count) {
            for (int t : extensions(sixes, 6)) {
                int next = left;
                for (int s : sixes) next -= size_of(t & s) - 3;
                if (next < 0) continue;
                // With a two-label intersection the other three lights
                // have unit weight and zero excess with every other row.
                if (pair_of_size_two && (next != left || size_of(t & 3) != 1)) continue;
                sixes.push_back(t);
                choose_sixes(next);
                sixes.pop_back();
            }
            return;
        }
        ++families;
        Rows options;
        for (int t = 1; t <= universe; ++t) {
            if (size_of(t) != 7 || !compatible(sixes, t)) continue;
            if (pair_of_size_two && size_of(t & 3) != 1) continue;
            cost[t] = 0;
            for (int s : sixes) cost[t] += size_of(t & s) - 3;
            if (cost[t] <= left) options.push_back(t);
        }
        for (int j = 0; j < 13; ++j)
            a[j] = count_if(sixes.begin(), sixes.end(), [j](int t) { return (t >> j) & 1; });
        sort(options.begin(), options.end(), [&](int x, int y) { return cost[x] < cost[y]; });
        complete(options, left);
    }

    void run(int expected_families, int expected_leaves, int expected_priced) {
        sixes = {63};
        if (pair_of_size_two) sixes.push_back(3 | (15 << 6));
        choose_sixes(six_count == 4 ? 0 : 3);
        cout << six_count << " sixes, " << seven_count << " sevens"
             << (pair_of_size_two ? ", exceptional pair" : "") << ": "
             << families << " families, " << leaves << " completions, " << priced << " priced\n";
        require(families == expected_families && leaves == expected_leaves &&
                priced == expected_priced, "enumeration totals changed");
    }
};

} // namespace links

int main() {
    using namespace links;
    Proposal p{1, vector<Int>(13), {}};
    p.prices[0] = 1;
    require(covers({1, 3}, p) && !covers({1, 2}, p), "incorrect row price check");
    p.prices[1] = 1;
    require(!covers({1, 2}, p), "accepted an overpriced cover");
    p.scale = p.prices[0] = 11;
    p.prices[1] = 10;
    require(!covers({1, 3}, p), "accepted equality in the strict bound");
    Search(4, 8, false).run(7, 21759811, 120);
    Search(4, 9, false).run(7, 48015075, 1048);
    Search(5, 8, false).run(357, 86720745, 100);
    Search(5, 8, true).run(12, 21321, 0);
}
