// Stage C helper: reduced homology modulo p of simplicial complexes on at most 24 vertices.
//
// Input (stdin), one complex per line: "id m p hex". The complex has the vertices 0..m-1; the
// set with bit mask s is a face when bit (s & 7) of byte (s >> 3) is set, and hex lists the
// bytes with two digits each. The empty set must be a face and the faces must be closed under
// taking subsets.
//
// Output, one line per complex: "id OK" when all reduced homology groups with coefficients
// modulo p vanish. Otherwise up to three lines "id CYCLE d count s1 s2 ..." for the lowest
// number d of vertices with a cycle of d-sets that is not a boundary: the sets s1, s2, ... are
// the support of such a cycle.
//
// Build: g++ -O2 -o fixed_complex_homology fixed_complex_homology.cpp
// Usage: fixed_complex_homology < complexes.txt > result.txt
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

typedef std::vector<std::pair<int, int>> Chain;  // (index, coefficient in 1..p-1), by index

static int inverse(int a, int p) {
    for (int b = 1; b < p; ++b)
        if (a * b % p == 1) return b;
    return 0;
}

int main() {
    std::string id, hex;
    int m, p;
    while (std::cin >> id >> m >> p >> hex) {
        const size_t total = (size_t)1 << m;
        std::vector<uint8_t> face(total);
        auto digit = [](char c) { return c <= '9' ? c - '0' : (c | 32) - 'a' + 10; };
        for (size_t s = 0; s < total; ++s) {
            int byte = digit(hex[2 * (s >> 3)]) * 16 + digit(hex[2 * (s >> 3) + 1]);
            face[s] = byte >> (s & 7) & 1;
        }
        // list[d]: the faces with d vertices; position[s]: the index of s in its list.
        std::vector<std::vector<uint32_t>> list(m + 2);
        std::vector<int> position(total, -1);
        for (size_t s = 0; s < total; ++s)
            if (face[s]) {
                int d = __builtin_popcountll(s);
                position[s] = (int)list[d].size();
                list[d].push_back((uint32_t)s);
            }
        // cycles: for the faces with d - 1 vertices, the chains with boundary 0 that the
        // reduction found, one for each column that reduced to 0.
        std::vector<Chain> cycles;
        std::vector<int> cycle_column;
        if (!list[0].empty()) {
            cycles.push_back(Chain{{0, 1}});
            cycle_column.push_back(0);
        }
        bool printed = false;
        for (int d = 1; d <= m + 1 && !printed; ++d) {
            const int rows = (int)list[d - 1].size(), columns = (int)list[d].size();
            std::vector<int> pivot_of_row(rows, -1);
            std::vector<Chain> reduced(columns), combination(columns);
            std::vector<Chain> next_cycles;
            std::vector<int> next_cycle_column;
            std::vector<int> work(rows, 0), mix(columns, 0);
            std::vector<int> touched;
            for (int j = 0; j < columns; ++j) {
                uint32_t s = list[d][j];
                int low = -1, sign = 1;
                for (uint32_t rest = s; rest; rest &= rest - 1) {
                    int row = position[s ^ (rest & -rest)];
                    work[row] = sign == 1 ? 1 : p - 1;
                    if (row > low) low = row;
                    sign = -sign;
                }
                touched.clear();
                mix[j] = 1;
                touched.push_back(j);
                while (true) {
                    while (low >= 0 && work[low] == 0) --low;
                    if (low < 0 || pivot_of_row[low] < 0) break;
                    int k = pivot_of_row[low];
                    // reduced[k] has its last entry at the row low.
                    int factor = (p - work[low] * inverse(reduced[k].back().second, p) % p) % p;
                    for (auto& entry : reduced[k])
                        work[entry.first] = (work[entry.first] + factor * entry.second) % p;
                    for (auto& entry : combination[k]) {
                        if (mix[entry.first] == 0) touched.push_back(entry.first);
                        mix[entry.first] = (mix[entry.first] + factor * entry.second) % p;
                    }
                }
                std::sort(touched.begin(), touched.end());
                touched.erase(std::unique(touched.begin(), touched.end()), touched.end());
                Chain chain;
                for (int index : touched) {
                    if (mix[index]) chain.push_back({index, mix[index]});
                    mix[index] = 0;
                }
                if (low < 0) {
                    next_cycles.push_back(chain);
                    next_cycle_column.push_back(j);
                } else {
                    pivot_of_row[low] = j;
                    combination[j] = chain;
                    for (int row = 0; row <= low; ++row)
                        if (work[row]) {
                            reduced[j].push_back({row, work[row]});
                            work[row] = 0;
                        }
                }
            }
            // A cycle of (d-1)-sets whose own face is no pivot row is not a boundary.
            std::vector<int> open;
            for (size_t c = 0; c < cycles.size(); ++c)
                if (pivot_of_row[cycle_column[c]] < 0) open.push_back((int)c);
            std::sort(open.begin(), open.end(), [&](int a, int b) {
                return cycles[a].size() < cycles[b].size();
            });
            for (size_t i = 0; i < open.size() && i < 3; ++i) {
                const Chain& chain = cycles[open[i]];
                printf("%s CYCLE %d %zu", id.c_str(), d - 1, chain.size());
                for (auto& entry : chain) printf(" %u", list[d - 1][entry.first]);
                printf("\n");
                printed = true;
            }
            cycles.swap(next_cycles);
            cycle_column.swap(next_cycle_column);
            if (columns == 0) break;
        }
        if (!printed) printf("%s OK\n", id.c_str());
    }
    return 0;
}
