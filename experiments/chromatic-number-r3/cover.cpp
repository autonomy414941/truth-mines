// For each row HNF, take the union of the radius masks of its input vectors.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

struct Vector {
    int x, y, z, t;
    std::uint64_t mask;
};

int main() {
    int first, last, size, bins;
    if (!(std::cin >> first >> last >> size >> bins) || first < 1 ||
        last > 53 || last < first || size < 0 || size > 20000 || bins < 1 || bins > 63)
        return 2;
    const auto goal = (std::uint64_t{1} << bins) - 1;
    std::vector<Vector> points(size);
    for (auto &p : points) {
        if (!(std::cin >> p.x >> p.y >> p.z >> p.t >> p.mask) || p.mask > goal)
            return 2;
        for (int x : {p.x, p.y, p.z, p.t})
            if (x < -64 || x > 64) return 2;
        if (!p.x && !p.y && !p.z && !p.t) return 2;
    }

    static std::vector<int> residues[54][54][54];
    for (int d = 1; d <= last; ++d)
        for (int f = 0; f < d; ++f)
            for (int e = 0; e < d; ++e)
                residues[d][f][f * e % d].push_back(e);

    long long count = 0;
    for (int k = first; k <= last; ++k)
    for (int a = 1; a <= k; ++a) if (k % a == 0)
    for (int b = 1; b <= k/a; ++b) if (k/a % b == 0)
    for (int c = 1; c <= k/a/b; ++c) if (k/a/b % c == 0) {
        const int d = k/a/b/c;
        for (int ab = 0; ab < b; ++ab)
        for (int ac = 0; ac < c; ++ac)
        for (int bc = 0; bc < c; ++bc) {
            std::vector<Vector> eligible;
            for (auto p : points) {
                if (p.x % a != 0) continue;
                int i = p.x/a, y = p.y - i*ab;
                if (y % b != 0) continue;
                int j = y/b, z = p.z - i*ac - j*bc;
                if (z % c == 0) eligible.push_back({i, j, z/c, p.t, p.mask});
            }
            for (int ad = 0; ad < d; ++ad)
            for (int bd = 0; bd < d; ++bd) {
                std::vector<std::uint64_t> covered(d, 0);
                int unfinished = d;
                for (auto w : eligible) {
                    // Solve w.z * cd = w.t - w.x * ad - w.y * bd modulo d.
                    int rhs = (w.t - w.x*ad - w.y*bd) % d;
                    if (rhs < 0) rhs += d;
                    int f = w.z % d;
                    if (f < 0) f += d;
                    for (int cd : residues[d][f][rhs]) {
                        if (covered[cd] == goal) continue;
                        covered[cd] |= w.mask;
                        if (covered[cd] == goal) --unfinished;
                    }
                    if (unfinished == 0) break;
                }
                if (unfinished != 0) {
                    auto cd = std::find_if(covered.begin(), covered.end(),
                                           [goal](auto value) { return value != goal; });
                    std::cerr << "uncovered HNF: " << a << ' ' << ab << ' ' << ac << ' '
                              << ad << ' ' << b << ' ' << bc << ' ' << bd << ' '
                              << c << ' ' << cd-covered.begin() << ' ' << d
                              << ", missing mask " << (goal ^ *cd) << '\n';
                    return 1;
                }
                count += d;
            }
        }
    }
    std::cout << count << '\n';
}
