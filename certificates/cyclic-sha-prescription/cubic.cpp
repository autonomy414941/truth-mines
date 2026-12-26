// Exact continued-fraction sums by three discrete logarithms.
// The caller checks the primitive symbol, generators, input triples and
// marginal consistency.  An absent third variable is encoded by (1,1).
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int N = 5077;
constexpr int max_modulus = 16000000;
using Count = std::int64_t;
std::array<int, N+1> symbol;
std::array<int, N> reciprocal;

void check(bool ok) {
    if (!ok) throw std::runtime_error("invalid arithmetic input");
}

std::vector<int> logs(int q, int g) {
    if (q == 1 && g == 1) return {0};
    check(1 < q && q < 65000 && 1 < g && g < q && (q-1)%7 == 0);
    std::vector<int> result(q,-1);
    int r = 1;
    for (int i=0; i<q-1; ++i) {
        check(r && result[r] == -1);
        result[r] = i%7;
        r = Count(r)*g%q;
    }
    check(r == 1);
    return result;
}

int path(int numerator, int denominator) {
    int prev = 1, cur = 0, answer = 0;
    while (denominator) {
        const int quotient = numerator/denominator;
        const int next = prev + quotient*cur;
        // Consecutive denominators bound next by the original modulus.
        const int r = cur%N;
        answer += symbol[r ? ((next%N)*reciprocal[r])%N : N];
        prev = cur;
        cur = next;
        numerator -= quotient*denominator;
        std::swap(numerator,denominator);
    }
    return answer;
}

int binom(int a, int k) {
    if (k == 0) return 1;
    if (k == 1) return a;
    if (k == 2) return a*(a-1)/2;
    return a*(a-1)*(a-2)/6;
}

void calculate(int q, int g, int r, int h, int u, int b) {
    auto x = logs(q,g), y = logs(r,h), z = logs(u,b);
    check(q>1 && r>1 && Count(q)*r*u<=max_modulus);
    int m = q*r*u;
    Count table[343] = {};
    int count = 0;
    #pragma omp parallel for reduction(+:table[:343],count)
    for (int a=1; a<m; ++a) {
        int i=x[a%q], j=y[a%r], k=z[a%u];
        if (i<0 || j<0 || k<0) continue;
        ++count;
        table[49*i + 7*j + k] += path(a,m);
    }
    std::cout << q << ' ' << r << ' ' << u << ' ' << count;
    for (int d=0; d<=3; ++d) {
        for (int i=0; i<=d; ++i) {
            for (int j=0; j<=d-i; ++j) {
                Count value = 0;
                for (int t=0; t<343; ++t) {
                    value += table[t]*binom(t/49,i)*binom((t/7)%7,j)
                             *binom(t%7,d-i-j);
                }
                std::cout << ' ' << value;
            }
        }
    }
    std::cout << '\n';
}
} // namespace

int main() {
    for (int& t : symbol) {
        check(bool(std::cin >> t) && -7<=t && t<=7);
    }
    reciprocal[1] = 1;
    for (int i=2; i<N; ++i)
        reciprocal[i] = (N - N/i)*reciprocal[N%i]%N;
    int q,g,r,h,u,b;
    while (std::cin >> q >> g >> r >> h >> u >> b)
        calculate(q,g,r,h,u,b);
    check(std::cin.eof());
}
