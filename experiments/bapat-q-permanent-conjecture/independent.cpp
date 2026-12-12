// Independent exact replay using all bidegrees and the individual marked rows.
// Build with a C++17 compiler and link against gmpxx and gmp.
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

#include <gmpxx.h>

using Z = mpz_class;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

struct Gaussian {
    Z x, y;

    Gaussian conjugate() const { return {x, -y}; }
    Z square() const { return x*x + y*y; }
    void addProduct(const Gaussian& a, const Gaussian& b) {
        x += a.x * b.x;
        x -= a.y * b.y;
        y += a.x * b.y;
        y += a.y * b.x;
    }
};

Gaussian operator*(const Gaussian& a, const Gaussian& b) {
    Gaussian out;
    out.addProduct(a, b);
    return out;
}

using Exponent = std::array<int, 4>;
using Polynomial = std::map<Exponent, Gaussian>;
using Line = std::array<Gaussian, 4>;

Polynomial append(const Polynomial& p, const Line& v) {
    Polynomial out;
    for (const auto& [exponents, coeff] : p) {
        for (int i = 0; i < 4; ++i) {
            auto e = exponents;
            ++e[i];
            out[e].addProduct(coeff, v[i]);
        }
    }
    return out;
}

// Mark X and Y in two different rows. Store the unmarked product, the
// two single marks, and their antisymmetrized double mark on the X,Y plane.
using Binary = std::vector<Gaussian>;
struct Marks {
    Binary p = {{1, 0}}, first, second, both;

    void push(const Gaussian& a, const Gaussian& b) {
        auto extend = [&](const Binary& f) {
            Binary out(f.size() + 1);
            for (size_t i = 0; i < f.size(); ++i) {
                out[i].addProduct(f[i], a);
                out[i+1].addProduct(f[i], b);
            }
            return out;
        };
        if (!first.empty()) {
            both = extend(both);
            for (size_t i = 0; i < first.size(); ++i) {
                both[i].addProduct(first[i], b);
                both[i].addProduct(second[i], {-a.x, -a.y});
            }
        }
        first = extend(first);
        second = extend(second);
        for (size_t i = 0; i < p.size(); ++i) {
            first[i].addProduct(p[i], a);
            second[i].addProduct(p[i], b);
        }
        p = extend(p);
    }
};

// At total degree d, plane j stores degree 4j in the first alphabet.
// Its index is the exponent of Y times the row width plus the exponent of V.
using Planes = std::vector<Binary>;

Planes multiply(const Planes& planes, const Polynomial& factor) {
    const int blocks = static_cast<int>(planes.size()) - 1;
    Planes next(blocks + 2);
    for (int j = 0; j <= blocks + 1; ++j)
        next[j].resize((4*j + 1) * (4*(blocks+1-j) + 1));
    for (const auto& [e, coeff] : factor) {
        if (coeff.square() == 0) continue;
        const int shift = e[0] + e[1];
        require(shift == 0 || shift == 4, "mixed term inside block");
        for (int j = 0; j <= blocks; ++j) {
            const int width = 4*(blocks-j) + 1;
            auto& dest = next[j + shift/4];
            for (int y = 0; y <= 4*j; ++y) {
                int offset = (y + e[1]) * (width + 4 - shift) + e[3];
                for (int v = 0; v < width; ++v)
                    dest[offset + v].addProduct(planes[j][y*width + v], coeff);
            }
        }
    }
    return next;
}

int main(int argc, char** argv) {
    const bool dump = argc == 3 && std::string(argv[2]) == "--masses";
    require(argc == 2 || dump, "usage: independent rows.txt [--masses]");
    std::ifstream input(argv[1]);
    const int n = 272;
    const std::array<Gaussian, 4> phases = {{{1,0}, {1,1}, {0,1}, {-1,1}}};
    Planes planes = {{{1,0}}};
    Marks marks;
    Z base = 1, raised = 1;
    for (int group = 0; group < n/4; ++group) {
        Gaussian a, b;
        require(bool(input >> a.x >> a.y >> b.x >> b.y), "missing row");
        Polynomial block = {{{0,0,0,0}, {1,0}}};
        for (const auto& phase : phases) {
            Gaussian scaled = Gaussian{8, 0} * phase;
            Gaussian x = scaled * a, y = scaled * b;
            block = append(block, {x, y, x.conjugate(), y.conjugate()});
            marks.push(x, y);
            Z diagonal = 2 * (x.square() + y.square());
            require(diagonal > 0, "zero vector");
            base *= diagonal;
            raised *= diagonal + 1;
        }
        planes = multiply(planes, block);
    }
    input >> std::ws;
    require(input.eof(), "extra input");
    std::vector<Z> f(n + 1, 1);
    for (int i = 1; i <= n; ++i) f[i] = f[i-1] * i;
    Z mass = 0, wedge = 0;
    for (int d = 0; d <= n; d += 4) {
        const auto& plane = planes[d/4];
        for (int y = 0; y <= d; ++y)
            for (int v = 0; v <= n-d; ++v)
                mass += plane[y*(n-d+1)+v].square() * f[d-y] * f[y] * f[n-d-v] * f[v];
    }
    require(marks.both.size() == n - 1, "wrong marked degree");
    for (int i = 0; i <= n-2; ++i)
        wedge += marks.both[i].square() * f[i] * f[n-2-i];

    const int c = n*(n-1)/2;
    require(mass > 0, "zero product norm");
    require(2000*wedge*base > 1001*c*mass*raised, "insufficient derivative gap");
    require(1001LL * (49999999LL - c) > 1000LL * 49999999LL, "interval too wide");
    // Compare a^C + b a^(C-1) 2W/(inflation P) with one directly.
    Z den, num;
    mpz_ui_pow_ui(den.get_mpz_t(), 50000000, c);
    mpz_ui_pow_ui(num.get_mpz_t(), 49999999, c-1);
    require(10000000*num * (49999999*raised*mass + 2*base*wedge) > 10000001*den*raised*mass,
            "rational comparison failed");
    if (dump) {
        std::cout << mass << '\n' << wedge << '\n' << base << '\n' << raised << '\n';
    } else {
        std::cout << "Verified 272 individual rows and strict decrease on [24999999/25000000, 1].\n";
    }
}
