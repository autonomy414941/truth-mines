"""Exact comparisons for diagonal complete intersections. Python 3.9+."""

from collections import Counter
from math import comb, gcd


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def sheaf_rows(N, d, C):
    """Primitive h^{d-q,q} via K-theory and Euler characteristics on P."""
    m = d + 1 + C

    def chi(a):
        # Euler characteristic of the restriction of O(-a) to the intersection.
        def ambient(l):
            return 1 if l == 0 else (-1)**(m-1) * choose(l-1, m-1)
        return sum((-1)**j * comb(C, j) * ambient(a + j*N) for j in range(C+1))

    values = [chi(a) for a in range(N*d + 1)]
    row = []
    for p in range(d + 1):
        # Coefficient of y^p in (1+yt)^m / ((1+y)(1+y t^N)^C), t=O(-1).
        e = sum((-1)**(p-i) * comb(m, i) * comb(C+j-1, j) * values[i + N*j]
                for i in range(p+1) for j in range(p-i+1))
        row.append((-1)**(d-p) * (e - (-1)**p))
    return row[::-1]


def age_tables(N, bound):
    """Count ordered nonzero letters by the vector of unit-order residue sums."""
    units = [u for u in range(1, N) if gcd(u, N) == 1 and 2*u <= N]
    # Pack one coordinate per byte. Addition is carry-free under this bound.
    assert bound * (N-1) < 256
    steps = [int.from_bytes(bytes(u*a % N for u in units), "little")
             for a in range(1, N)]
    counts = Counter({0: 1})
    ans = {}
    for s in range(1, bound+1):
        after = Counter()
        for sums, multiplicity in counts.items():
            for inc in steps:
                after[sums + inc] += multiplicity
        counts = after
        r = s - 2
        bins = Counter()
        for sums, multiplicity in counts.items():
            if (sums & 255) % N:
                continue
            sums = sums.to_bytes(len(units), "little")
            assert all(a % N == 0 for a in sums)
            ks = [a//N - 1 for a in sums]
            bins[ks[0], min(min(ks), r - max(ks))] += multiplicity
        assert sum(bins.values()) * N == (N-1)**s + (-1)**s * (N-1)
        ans[s] = bins
    return ans


def compare(N, d, C, tables):
    m = d + 1 + C
    row = [0]*(d+1)
    cuts = [0]*(1+d//2)
    for s in range(d+2, m+1):
        r, h = s-2, s-2-d
        for (k, f), count in tables[s].items():
            c = max(0, f-h)
            copies = comb(m, s) * count
            total = 0
            for q in range(-h, d+h+1):
                # k for b and r-k for -b in the dual.
                lhs = choose(k, q) * choose(r-k, d-q)
                rhs = choose(r-k, h+q-k) * choose(k, k-q)
                assert lhs == rhs
                if lhs:
                    assert c <= min(q, d-q)
                    row[q] += copies * lhs
                    total += lhs
            assert total == comb(r, d)
            q0 = max(0, k-h)
            assert choose(k, q0) * choose(r-k, d-q0) > 0
            if k == f:
                assert c == q0
            for i in range(c+1):
                cuts[i] += copies * total
    assert row == sheaf_rows(N, d, C), (N, d, C, row)
    euler = N**C * sum(comb(m, d-i)*(-N)**i * comb(C+i-1, i)
                       for i in range(d+1))
    assert sum(row) == cuts[0] == (-1)**d * (euler - d - 1)
    return cuts


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    examples = {(2, 6, 5), (3, 7, 4), (4, 8, 3), (5, 6, 3), (8, 8, 2)}
    n = 0
    for N in range(2, 14):
        tables = age_tables(N, 19)
        for d in range(1, 10):
            for C in range(1, 10):
                result = compare(N, d, C, tables)
                n += 1
                if (N, d, C) in examples:
                    print(N, d, C, *result)
    print("complete intersections checked", n)


if __name__ == "__main__":
    main()
