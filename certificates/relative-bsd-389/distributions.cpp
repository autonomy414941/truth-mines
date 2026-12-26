// Exact path sums on X_0(389). Only the 390 independently checked
// edge values enter as input. No stored L-values or local factors.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using U = std::uint32_t;
using I = std::int64_t;
constexpr U level = 389;
std::array<int, level+1> edge;
std::array<U, level> inverse;

// The convergent denominators never exceed b_initial < 2^32.
// The first edge, (0:1), is zero. Each index product is <= 388^2.
int path_sum(U a, U b) {
    U prev = 0, cur = 1;
    int value = 0;
    while (a != 0) {
        const U next = (b/a)*cur + prev;
        const U c = cur % level;
        value += edge[c ? ((next%level)*inverse[c])%level : level];
        prev = cur;
        cur = next;
        const U rem = b%a;
        b = a;
        a = rem;
    }
    return value;
}

std::vector<int> logs(U m, U g, U order, U totient) {
    std::vector<int> table(m, -1);
    U x = 1;
    for (U i=0; i<totient; ++i) {
        if (table[x] != -1) throw std::runtime_error("early cycle");
        table[x] = int(i%order);
        x = x*g % m;
    }
    if (x != 1) throw std::runtime_error("wrong order");
    return table;
}

void calculate(int n, int mask) {
    // Bits 0,1,2 specify the exact prime-to-5 conductor.
    const U r = n==0 ? 1 : n==1 ? 5 : 25;
    const U pm = n==0 ? 1 : 5*r;
    const U m = pm * ((mask&1)?251u:1u) * ((mask&2)?751u:1u) * ((mask&4)?641u:1u);
    const U dim = r * ((mask&1)?25u:1u) * ((mask&2)?25u:1u) * ((mask&4)?5u:1u);
    const auto a = logs(251, 6, 25, 250);
    const auto b = logs(751, 3, 25, 750);
    const auto c = logs(641, 3, 5, 640);
    const auto t = n==0 ? std::vector<int>{0} : logs(pm, 2, r, 4*r);
    std::vector<I> sums(dim);

    // The terms at i and m-i agree, both for the positive symbols
    // and for the odd-order indices. At most 48 Euclidean steps per
    // term and |edge| <= 2 give a total absolute sum < 3 * 10^11.
    #pragma omp parallel num_threads(4)
    {
        std::vector<I> local(dim);
        #pragma omp for schedule(static)
        for (U i=1; i<=m/2; ++i) {
            int slot = 0;
            if (n && !(i%5)) continue;
            if (mask&1) {
                const int j = a[i%251];
                if (j<0) continue;
                slot = j;
            }
            if (mask&2) {
                const int j = b[i%751];
                if (j<0) continue;
                slot = 25*slot+j;
            }
            if (mask&4) {
                const int j = c[i%641];
                if (j<0) continue;
                slot = 5*slot+j;
            }
            slot = int(r)*slot + t[i%pm];
            local[slot] += 2*path_sum(i,m);
        }
        #pragma omp critical
        {
            for (U j=0; j<dim; ++j) sums[j] += local[j];
        }
    }
    std::cout << n << " " << mask << " " << m;
    for (auto v : sums) std::cout << " " << v;
    std::cout << '\n';
}
}

int main() {
    for (int &v : edge) {
        if (!(std::cin >> v) || v < -2 || v > 2) return 1;
    }
    if (edge[level] != 0 || edge[0] != 0) return 1;
    for (U i=1; i<level; ++i) {
        for (U j=1; j<level; ++j) if (i*j%level == 1) inverse[i]=j;
        if (!inverse[i]) return 1;
    }
    // At n=2 the full mask is reconstructed by the projected
    // threefold difference, so m <= 25*251*751*641 = 3020728525.
    for (int n=0; n<=2; ++n)
        for (int mask=0; mask<=7; ++mask)
            if ((n || mask) && (n!=2 || mask<7)) calculate(n,mask);
    return 0;
}
