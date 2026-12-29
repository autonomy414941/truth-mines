"""Hilbert function and dimension checks for complete intersection cylinders.

All computations are over the integers. No third-party packages are needed.
"""

from itertools import combinations_with_replacement
from math import comb


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def hilbert(n, degrees, d):
    """Coefficients of prod(1-z^b_i)/(1-z)^(n+1), through degree d."""
    values = [comb(n + i, n) for i in range(d + 1)]
    for b in degrees:
        for j in range(d, b - 1, -1):
            values[j] -= values[j-b]
    return values


def space_dimension(n, degrees, d):
    h = hilbert(n, degrees, d)
    return sum(h[b] for b in degrees) - h[d]


def binomial_difference(c, d, length, k):
    """Section 4, expansion in the number of quadratic entries."""
    def coeff(i):
        return comb(c + i, c) if i >= 0 else 0

    value = k * (coeff(d-1) - length - coeff(2) + 1)
    value += comb(k, 2) * (coeff(d-2) - 2*coeff(1))
    value += comb(k, 3) * (coeff(d-3) - 3)
    value += sum(comb(k, i) * coeff(d-i) for i in range(4, min(k, d)+1))
    return value


def descent_difference(n, ds, d):
    """Compare lowering one maximal entry with the coefficient formula."""
    t = ds[-1]
    p = hilbert(n - 1, ds[:-1], d)
    loss = sum(p[a-t+1] for a in ds[:-1] if a >= t-1)
    return p[d-t+1] - p[t] - loss


def check_comparisons():
    quadratics = descents = boundary = 0
    for c in range(2, 18):
        for d in range(4, 19):
            limit = (comb(c+d, c) - c-2) // c
            # For enormous ranks these samples use the same dimension
            # formula without expanding a tuple of millions of ones.
            for r in {min(limit, 9), limit, limit+1}:
                dim0 = r*(c+1) - comb(c+d, c)
                require((dim0 < r-c-1) == (r <= limit), ("cutoff", c, d, r))
                for k in range(min(20, r)+1):
                    h = hilbert(c+k, [2]*k, d)
                    dim = (r-k)*h[1] + k*h[2] - h[d]
                    value = binomial_difference(c, d, r, k)
                    require(dim0-dim == value, (c, d, r, k))
                    if r <= limit and k:
                        exception = (c, d, r) == (2, 4, 5) and k <= 3
                        require(value >= 0 and (value == 0) == exception,
                                ("linear comparison", c, d, r, k))
                    quadratics += 1
                boundary += 1
    for c in range(2, 8):
        for d in range(6, 13):
            for r in range(1, 9):
                for ds in combinations_with_replacement(range(1, d//2+1), r):
                    if ds[-1] < 3:
                        continue
                    n = r+c
                    new = ds[:-1] + (ds[-1]-1,)
                    value = space_dimension(n, new, d) - space_dimension(n, ds, d)
                    require(value == descent_difference(n, ds, d) > 0, (n, d, ds))
                    descents += 1
    print(f"{boundary} cutoff checks, {quadratics} binomial comparisons, "
          f"{descents} maximal-entry descents")


def check_examples():
    quintic = [space_dimension(10, (1,)*(8-k)+(2,)*k, 5) for k in range(9)]
    require(quintic == [3, 1, -5, -18, -44, -93, -180, -326, -559], quintic)
    print("Quintic ninefold, reduced dimensions:", quintic)

    quadric = []
    for k in range(1, 9):
        # The ambient quadric is fixed, so its equation contributes no motion.
        free = [1]*(8-k)+[2]*(k-1)
        h = hilbert(10, [2]+free, 4)
        quadric.append(sum(h[b] for b in free) - h[4])
    require(quadric == [3, 2, 0, -4, -12, -27, -53, -95], quadric)
    print("Quartic on a fixed quadric, reduced dimensions:", quadric)
    isotropic = []
    for k in range(3):
        r = k+2
        orthogonal = (r+1)*(10-r)-comb(r+2, 2)
        isotropic.append(orthogonal + space_dimension(r, [2]*k, 4))
    require(isotropic == [3, 2, 0], isotropic)
    print("Isotropic linear spans, reduced dimensions:", isotropic)


if __name__ == "__main__":
    check_examples()
    check_comparisons()
    print("All dimension checks passed.")
