// Arithmetic at conductor 101 * 151 * 125. The path vector is the
// primitive one certified by the all-layers check in this family.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace conic {
using I = std::int64_t;
constexpr I modulus = 1953125; // 5^9
constexpr I small = 78125;     // 5^7
constexpr int size = 625;
using Element = std::array<I, size>; // x^i y^j in slot 25*i+j

inline void require(bool ok, const char* error) {
    if (!ok) throw std::runtime_error(error);
}

inline I residue(I x) {
    I t = x % modulus;
    return t >= 0 ? t : t + modulus;
}

inline Element scalar(I x) {
    Element s{};
    s[0] = residue(x);
    return s;
}

inline Element operator+(const Element& a, const Element& b) {
    Element s;
    for (int i = 0; i < size; ++i) s[i] = residue(a[i]+b[i]);
    return s;
}

inline Element operator*(const Element& a, const Element& b) {
    // At most 625 products per folded coefficient, < 2.4*10^15.
    I tmp[50][50]{};
    for (int i=0; i<25; ++i)
        for (int j=0; j<25; ++j)
            for (int k=0; k<25; ++k)
                for (int l=0; l<25; ++l)
                    tmp[i+k][j+l] += a[25*i+j] * b[25*k+l];
    Element s;
    for (int i=0; i<25; ++i)
        for (int j=0; j<25; ++j)
            s[25*i+j] = residue(tmp[i][j]+tmp[i][j+25]+tmp[i+25][j]+tmp[i+25][j+25]);
    return s;
}

inline bool linear(const Element& a, int x, int y) {
    I sum = 0, dx = 0, dy = 0;
    for (int i=0; i<size; ++i) {
        sum += a[i];
        dx += (i/25)*a[i];
        dy += (i%25)*a[i];
    }
    return residue(sum)==0 && dx%5==x && dy%5==y;
}

struct Matrix {
    Element a, b, c, d;
};

inline Matrix fifth(const Matrix& v) {
    auto times = [](const Matrix& x, const Matrix& y) {
        return Matrix{x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d,
                      x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d};
    };
    Matrix w = times(v,v);
    return times(times(w,w),v);
}

inline std::vector<int> indices(int m, int phi, int g) {
    std::vector<int> a(m,-1);
    int x=1;
    for (int i=0; i<phi; ++i) {
        require(a[x]==-1, "wrong primitive root");
        a[x]=i%25;
        x=x*g%m;
    }
    require(x==1, "wrong group order");
    return a;
}

using Polynomial = std::array<Element,25>; // powers of gamma

inline Polynomial distribution(const char* path) {
    constexpr int N = 389, m = 101*151*125;
    std::ifstream in(path);
    int edge[N+1], inv[N]{};
    for (int& a : edge) require((in>>a) && -2<=a && a<=2, "symbol data");
    require(edge[N]==0 && !(in>>std::ws).bad() && in.eof(), "symbol length");
    for (int i=1; i<N; ++i) {
        for (int j=1; j<N; ++j) if (i*j%N==1) inv[i]=j;
        require(inv[i]!=0, "bad level");
    }
    const auto A=indices(101,100,2), B=indices(151,150,6), C=indices(125,100,2);
    Polynomial f{};
    for (int a=1; a<m; ++a) {
        const int i=A[a%101], j=B[a%151], k=C[a%125];
        if (i<0 || j<0 || k<0) continue;
        // Denominators of successive convergents, all <= m. The first
        // edge at infinity is zero. Fewer than 40 steps per numerator.
        int u=m, v=a, prev=0, cur=1, s=0;
        while (v) {
            int next=(u/v)*cur+prev;
            int b=cur%N;
            s+=edge[b ? (next%N)*inv[b]%N : N];
            prev=cur; cur=next;
            int r=u%v;
            u=v; v=r;
        }
        f[k][25*i+j]+=s;
    }
    return f;
}

inline int quad(int x,int y,int z) {
    return (2*x*x + y*y + z*z + 4*x*z + 3*y*z)%5;
}

inline void check_directions(const Polynomial& p) {
    // For scales h=5 and 25 the first four binomial terms only use
    // the exponent mod 5. The constant term is checked over Z.
    int exceptional=0;
    for (int x=0; x<5; ++x)
        for (int y=0; y<5; ++y)
            for (int z=0; z<5; ++z) {
                if (!(x||y||z)) continue;
                I a[5]{};
                for (int k=0; k<25; ++k)
                    for (int i=0; i<size; ++i)
                        a[((i/25)*x+(i%25)*y+k*z)%5]+=p[k][i];
                for (int i=1; i<=4; ++i)
                    for (int j=4; j>=i; --j) a[j-1]+=a[j];
                int q=quad(x,y,z);
                require(a[0]==0 && a[1]%5==0 && (a[2]-2*q)%5==0, "wrong quadratic");
                if (!q) {
                    require(a[3]%5==0 && a[4]%5!=0, "quartic contact");
                    ++exceptional;
                }
            }
    require(exceptional==24, "conic size");
    std::cout << "Verified the ternary quadratic and quartic contact at 24 vectors.\n";
}

inline Matrix read_action(const char* path, const Polynomial& p, bool tamper) {
    std::ifstream in(path);
    Element b,u,v;
    for (Element* r : {&b,&u,&v})
        for (I& a : *r) require((in>>a) && 0<=a && a<modulus, "action data");
    require(!(in>>std::ws).bad() && in.eof(), "extra action data");
    if (tamper) {
        b[25]=residue(b[25]+modulus/5);
        b[0]=residue(b[0]-modulus/5);
    }
    require(linear(b,3,1) && linear(u,2,1) && linear(v,1,0), "wrong linear parts");
    const Element one_b=scalar(1)+b, uv=u*v;
    // Remainder of theta(gamma)-60*(gamma^25-1) in the basis 1, t
    // for gamma=1+b+t and t^2=uv. Every operation is modulo 5^9.
    Element a0=scalar(-60), a1{};
    for (int j=24; j>=0; --j) {
        Element z=one_b*a0+uv*a1+p[j];
        a1=a0+one_b*a1;
        a0=z;
    }
    require(a0+scalar(60)==Element{} && a1==Element{}, "nonzero determinant remainder");
    std::cout << "Verified both remainder coordinates modulo 5^9.\n";
    return {one_b,u,v,one_b};
}
} // namespace conic
