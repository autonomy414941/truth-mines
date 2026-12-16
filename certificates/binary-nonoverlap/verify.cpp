// Independent replay of the split tree in TruthMines.NonOverlappingCodes.
// The stream supplies only branch indices and leaf weight choices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <zlib.h>

namespace {
using Nat = std::uint64_t;
using Wide = __uint128_t;
constexpr int first = 36, last = 51;
constexpr int denominator = 256;
using Series = std::array<Nat, last + 1>;

struct Witness {
    Nat size;
    // Left counts are one on 1,2,3,4 and the listed positive indices.
    int extra1, extra2;
};
constexpr Witness targets[last - first + 1] = {
    {390756098, 7, 0},       {757394656, 7, 0},       {1470237509, 6, 0},
    {2863863696, 6, 0},      {5578496817, 6, 0},      {10866308613, 6, 0},
    {21166394233, 6, 0},     {41229847303, 6, 0},     {80311284475, 6, 0},
    {156437698320, 6, 0},    {304858476436, 6, 8},    {595368440308, 6, 8},
    {1162715184506, 6, 8},   {2275600946906, 6, 7},   {4454751140788, 6, 7},
    {8739089177552, 5, 0}
};

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

// Every stored coefficient and mass is <= 2^60. Thus at most 52 products
// fit in a 128-bit accumulator. Check the larger final products separately.
Nat store(Wide value) {
    require(value <= (Wide{1} << 60), "coefficient out of range");
    return static_cast<Nat>(value);
}

Wide multiply(Wide a, Wide b) {
    Wide value;
    require(!__builtin_mul_overflow(a, b, &value), "product overflow");
    return value;
}

Nat product(const Series& f, const Series& g, int i, int start, int end) {
    Wide value = 0;
    for (int j = start; j <= std::min(i, end); ++j)
        value += Wide{f[j]} * g[i - j];
    return store(value);
}

void lowerBounds() {
    for (int n = first; n <= last; ++n) {
        const auto [size, x, y] = targets[n - first];
        Series left{0, 1}, right{0, 1};
        for (int i = 2; i < n; ++i) {
            const Nat count = product(left, right, i, 1, i - 1);
            left[i] = (i <= 4 || i == x || i == y);
            require(count >= left[i], "infeasible profile");
            right[i] = count - left[i];
        }
        require(product(left, right, n, 1, n - 1) == size, "wrong witness size");
    }
}

Nat mass(const Series& p, const Series& f, int k, int h) {
    Wide value = 0;
    for (int i = k; i <= h; ++i)
        value += Wide{product(p, f, i, k, i)} << (h - i);
    return store(value);
}

void sharpen(const Series& p, const Series& w, const Series& z, int k,
             int n, Nat a, Nat b, Nat excess) {
    const int h = n / 2;
    require(k <= h, "no quadratic correction available");
    const Nat l = mass(p, z, k, h), upper = mass(p, w, k, h);
    require(l <= upper, "inconsistent masses");

    // Test the rank-one minorant for d_i = 2^(h-i) by grouping pairs
    // with the same s = n-i-j. All shifts here are between 0 and 45.
    const Wide rho = Wide{1} << (2 * (h - k));
    Wide gamma = Wide{1} << 120;
    for (int s = n - 2 * h; s <= n - 2 * k; ++s)
        gamma = std::min(gamma, Wide{w[s]} << (n - 2 * k - s));

    const Nat c = std::min(a, b);
    const Wide factor = Wide{a} * b * upper + Wide{upper - l} * c * c;
    const Wide correction = multiply(multiply(gamma, l), factor);
    require(rho * denominator * denominator * excess <= correction,
            "upper bound fails at leaf");
}

struct Replay {
    gzFile stream;
    Nat nodes = 0, sharpened = 0;

    int readCode() {
        const int low = gzgetc(stream), high = gzgetc(stream);
        require(low >= 0 && high >= 0, "missing tree node");
        return low + 256 * high;
    }

    // Prove Tree.leaf or Tree.sharpen for each length in [lo, hi].
    void terminal(const Series& A, const Series& B, const Series& p,
                  int m, int lo, int hi, Nat a) {
        const Nat b = denominator - a;
        int k = 3;
        while (k <= lo && !p[k]) ++k;
        require(k <= lo, "no residual degree");
        Series w{1}, square{}, z{1};
        for (int i = 1; i <= hi - k; ++i) {
            if (i >= k)
                square[i - k] = product(w, w, i - k, 0, i - k);
            const Wide nonlinear = product(p, square, i, k, 2 * m);
            const Wide u = product(B, w, i, 1, m) +
                (a * nonlinear + denominator - 1) / denominator;
            const Wide v = product(A, w, i, 1, m) +
                (b * nonlinear + denominator - 1) / denominator;
            w[i] = store(std::max(u, v));
        }
        bool haveLower = false;
        for (int n = lo; n <= hi; ++n) {
            const Nat upper = product(p, w, n, k, 2 * m);
            const Nat target = targets[n - first].size;
            if (upper <= target) continue;
            if (!haveLower) {
                for (int i = 1; i <= hi / 2 - k; ++i)
                    z[i] = std::min(product(A, z, i, 1, m), product(B, z, i, 1, m));
                haveLower = true;
            }
            sharpen(p, w, z, k, n, a, b, upper - target);
            ++sharpened;
        }
    }

    // Prove every length in [first, hi] for this pair of lower polynomials.
    // Reconstruct P = AB + 2X - A - B afresh, including its high terms.
    void visit(Series A, Series B, int hi, int depth) {
        require(depth <= 64 && ++nodes <= 22000000, "tree exceeds limits");
        int m = last / 2;
        while (m > 2 && A[m] == 0 && B[m] == 0) --m;
        Series p{};
        for (int i = 1; i <= 2 * m; ++i) {
            const Nat total = product(A, B, i, 1, m) + (i == 1 ? 2 : 0);
            require(total >= A[i] + B[i], "negative residual");
            p[i] = store(total - A[i] - B[i]);
        }
        require(p[1] == 0 && p[2] == 0, "unexpected low degree");

        const int code = readCode();
        if (code >= 32768) {
            const int j = code - 32768;
            require(j >= 3 && j <= last / 2 && p[j] > 0, "invalid split");
            const Nat x = (p[j] + 1) / 2, y = p[j] + 1 - x;
            Series next = A;
            next[j] = store(A[j] + x);
            visit(next, B, hi, depth + 1);
            B[j] = store(B[j] + y);
            visit(A, B, hi, depth + 1);
        } else {
            const int lo = first + code / (denominator + 1);
            require(lo <= hi, "empty range");
            terminal(A, B, p, m, lo, hi, code % (denominator + 1));
            if (lo > first) visit(A, B, lo - 1, depth + 1);
        }
    }
};
} // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 2, "expected one certificate");
        lowerBounds();
        Replay replay{gzopen(argv[1], "rb")};
        require(replay.stream != nullptr, "cannot open tree");
        replay.visit(Series{0, 1, 1}, Series{0, 1}, last, 0);
        require(gzgetc(replay.stream) == -1 && gzeof(replay.stream), "trailing data or read failure");
        require(gzclose(replay.stream) == Z_OK, "invalid compressed stream");
        std::cout << "Verified exact binary non-overlapping maxima from 36 to 51 across "
                  << replay.nodes << " nodes with " << replay.sharpened << " quadratic bounds.\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
