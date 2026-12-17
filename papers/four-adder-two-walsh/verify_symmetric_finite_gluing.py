"""Exact finite checks for the midpoint proof, not a finite search proof."""

from math import comb, isqrt


def determinant(entries):
    a = [list(row) for row in entries]
    last = 1
    for k in range(len(a) - 1):
        pivot = a[k][k]
        if pivot == 0:
            raise ValueError("unexpected zero pivot")
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                numerator = a[i][j] * pivot - a[i][k] * a[k][j]
                a[i][j], rem = divmod(numerator, last)
                if rem:
                    raise ValueError("nonexact Bareiss division")
            a[i][k] = 0
        last = pivot
    return a[-1][-1]


def convolution_power(weights, n):
    place = [sum(((x >> i) & 1) * 5 ** i for i in range(n))
             for x in range(2 ** n)]
    powers = {0: 1}
    for _ in range(4):
        out = {}
        for k, v in powers.items():
            for j, a in zip(place, weights):
                out[k+j] = out.get(k+j, 0) + a * v
        powers = out
    return powers.values()


def square_root_power_bounds(coeffs):
    scale = 10 ** 60
    lo = hi = 0
    for c in coeffs:
        q = isqrt(c * scale ** 2)
        lo += c * q
        hi += c * (q + 1)
    return lo, hi


def check():
    if 2 * 1224 ** 2 >= 3 * 1000 ** 2 or 8 * 782 ** 4 >= 3 * 1000 ** 4:
        raise ValueError("quarter-power certificate")
    if 1224 + 782 <= 2 * 1000:
        raise ValueError("quarter-power lower bound")
    minors = 0
    for h in (2, 4, 8, 16, 32, 64):
        r = h
        while r >= 2:
            N = 2*h-r
            a = [[comb(N, N//2+i-j) for j in range(1+r//2)]
                 for i in range(1+r//2)]
            for j in range(1+r//2):
                for i in range(j, 1+r//2):
                    rows = list(range(j)) + [i]
                    m = determinant([a[k][:j+1] for k in rows])
                    if m <= 0:
                        raise ValueError(("Cholesky minor", h, r, i, j))
                    minors += 1
            r //= 2
    direct = 0
    for n in (2, 3):
        size = 2 ** n
        _, fair_hi = square_root_power_bounds(convolution_power([1]*size, n))
        for seed in range(1, 24):
            first = [((seed + 3*i + 1)**3 + i*seed) % 23 for i in range(size//2)]
            weights = first + first[::-1]
            if sum(weights) == 0 or len(set(weights)) == 1:
                continue
            lo, _ = square_root_power_bounds(convolution_power(weights, n))
            if lo * size**6 <= fair_hi * sum(weights)**6:
                raise ValueError(("strict order-3/2 check", n, seed))
            direct += 1
    print(f"{minors} positive binomial minors; {direct} strict finite order-3/2 cases")


if __name__ == "__main__":
    check()
