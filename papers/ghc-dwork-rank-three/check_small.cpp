// Prime-volume check for the rank-three jump lists.
// Compile with c++ -std=c++17 -O3 check_small.cpp -o check_small
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>

using Triple = std::array<int, 3>;
using List = std::pair<Triple, Triple>;

int residue(int x, int p) {
    x %= p;
    return x < 0 ? x + p : x;
}

int inverse(int x, int p) {
    for (int i = 1; i < p; ++i)
        if (residue(i*x, p) == 1) return i;
    throw std::runtime_error("not invertible");
}

Triple affine(Triple r, int m, int a, int p) {
    for (int& x : r) x = residue(m*(x-a), p);
    std::sort(r.begin(), r.end());
    return r;
}

bool first(Triple r, int p) {
    // Minimize the third letter after mapping two entries to 0,1.
    for (int a : r)
        for (int b : r)
            if (a != b && affine(r, inverse(b-a, p), a, p) < r) return false;
    return true;
}

bool doubled(Triple r, Triple s, int p) {
    const int t = r[0]+r[1]+r[2];
    for (int& x : r) x = residue(t-2*x, p);
    std::sort(r.begin(), r.end());
    return r == s;
}

bool test(const Triple& r, const Triple& s, int p) {
    // For every multiplier and each vertex the quintuple sum is 2p or 3p.
    // A change of sign interchanges the two values.
    for (int u = 1; u <= p/2; ++u) {
        int x[3], y[3], total = 0;
        for (int j = 0; j < 3; ++j) {
            x[j] = u*r[j] % p;
            y[j] = u*s[j] % p;
            total += x[j]-y[j];
        }
        for (int j = 0; j < 3; ++j) {
            int a = total, b = -total;
            for (int k = 0; k < 3; ++k) {
                a += p*((x[k] < x[j]) - (y[k] < x[j]));
                b += p*((y[k] < y[j]) - (x[k] < y[j]));
            }
            // Both signed sums must be -p or 0.
            if ((a && a != -p) || (b && b != -p)) return false;
        }
    }
    return true;
}

std::set<List> exceptional() {
    Triple a{0,1,3}, b{2,7,18};
    std::set<List> result;
    for (int k = 0; k < 2; ++k) {
        for (int i : a)
            for (int j : a)
                if (i != j) {
                    int u = inverse(j-i, 23);
                    result.emplace(affine(a,u,i,23), affine(b,u,i,23));
                }
        std::swap(a,b);
    }
    return result;
}

int main() {
    const auto ex = exceptional();
    if (ex.size() != 12) return 1;
    int primes = 0;
    long long tests = 0;
    for (int p = 7; p <= 419; p += 2) {
        bool prime = true;
        for (int i = 2; i*i <= p; ++i)
            if (p % i == 0) prime = false;
        if (!prime) continue;
        ++primes;
        std::set<List> found;
        for (int z = 2; z < p; ++z) {
            Triple r{0,1,z};
            if (p != 23 && !first(r,p)) continue;
            for (int i = 2; i < p; ++i)
                for (int j = i+1; j < p; ++j) {
                    int k = residue(1+z-i-j,p);
                    if (k <= j || z == i || z == j || z == k) continue;
                    Triple s{i,j,k};
                    ++tests;
                    if (test(r,s,p) && !doubled(r,s,p) && !doubled(s,r,p))
                        found.emplace(r,s);
                }
        }
        if (p == 23 ? found != ex : !found.empty()) {
            std::cerr << "failed at " << p << "\n";
            return 1;
        }
    }
    std::cout << primes << " primes, " << tests << " tests, "
              << ex.size() << " exceptional normalized lists at 23\n";
    return 0;
}
