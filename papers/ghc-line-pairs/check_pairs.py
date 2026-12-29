"""Two independent evaluations of the line-pair intersection matrix.

The first uses Lascoux-Schützenberger transition and two projective
bundle integrations. The second uses the closed coefficient table.
The triples are stored as (A, B, C), with B the mixed coefficient.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial, prod


def check(condition, data):
    if not condition:
        raise ArithmeticError(data)


def multiply(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            key = tuple(i + j for i, j in zip(a, b))
            out[key] = out.get(key, 0) + x * y
    return {key: c for key, c in out.items() if c}


def exchange(w, i, j):
    v = list(w)
    v[i], v[j] = v[j], v[i]
    return tuple(v)


@lru_cache(None)
def schubert(w):
    if tuple(sorted(w)) == w:
        return {(0, 0, 0): 1}
    j = max(i for i in range(len(w) - 1) if w[i] > w[i + 1])
    k = max(i for i in range(j + 1, len(w)) if w[i] < w[j])
    v = exchange(w, j, k)
    check(j < 3, w)
    result = multiply({tuple(int(h == j) for h in range(3)): 1}, schubert(v))
    for i in range(j):
        if v[i] < v[j] and not any(v[i] < z < v[j] for z in v[i + 1:j]):
            for key, value in schubert(exchange(v, i, j)).items():
                result[key] = result.get(key, 0) + value
    return result


def polynomials(n, codim):
    for i in range(min(n, codim) + 1):
        for j in range(min(n - 1, codim - i) + 1):
            k = codim - i - j
            if k <= n - 2:
                values = list(range(n + 1))
                front = [values.pop(u) for u in (i, j, k)]
                yield (i, j, k), schubert(tuple(front + values))


def extend(p, a, b):
    return [a * x + b * y for x, y in zip(p + [0], [0] + p)]


@lru_cache(None)
def residual(ds, a, at_z):
    p = [1]
    for d in ds:
        for j in range(d):
            if at_z:
                p = extend(p, j * a, d - j)
            else:
                p = extend(p, j * a + (d - 1 - j) * (1 - a), 1)
    return p


def coef(p, i):
    return p[i] if 0 <= i < len(p) else 0


@lru_cache(None)
def first(n, ds, i, j, k, l, swap=False):
    """Integrate a^i b^j t^k z^l against the first square, optionally swapped."""
    result = 0
    for a, b in [(1, 0), (0, 1)]:
        for at_z in (False, True):
            if not at_z:
                base, shift = a**i * b**(j + k), l
            elif not swap:
                base, shift = a**i * b**j, k + l
            else:
                base, shift = a**i * b**(k + l), j
            p = residual(ds, a, at_z)
            value = coef(p, n - 1 - shift) - a * coef(p, n - shift)
            result += (a - b) * (1 if at_z else -1) * base * value
    return result


def direct(n, ds, poly, diagonal):
    a = b = c = 0
    for (i, j, k), mult in poly.items():
        u = first(n, ds, i, j, 0, k)
        if diagonal:
            a += mult * (first(n, ds, i, j, 1, k) - first(n, ds, i, j, 0, k + 1))
            continue
        a += mult * u
        c += mult * first(n, ds, i, j, 0, k, True)
        mix = u - first(n, ds, i, j, k, 0)
        if not i and k:
            mix += first(n, ds, 0, j + 1, k - 1, 0)
        elif not i and j:
            mix += first(n, ds, 0, j - 1, 1, 0, True)
        b += mult * mix
    return (a, a, a) if diagonal else (a, b, c)


@lru_cache(None)
def coefficients(ds):
    dpoly = [prod(ds)]
    mpoly = [1]
    for d in ds:
        for j in range(1, d):
            dpoly = extend(dpoly, d - j, j)
            mpoly = extend(mpoly, 1, j)
    delta = prod(factorial(d) for d in ds)
    check(dpoly[0] == sum(mpoly) == delta and dpoly == dpoly[::-1], ds)
    return dpoly, mpoly


def table(c, ds, code, diagonal):
    i, j, k = code
    d, m = coefficients(ds)
    if diagonal:
        val = 0
        if j == 0 and i > 0:
            if i <= c:
                val = coef(m, c + 1 - i) - int(i == c)
            elif i == c + 1:
                val = 1
        return val, val, val
    p = k - c + 1
    if i == 0 and j <= k:
        tail = sum(m[p:])
        x = coef(d, p) - tail
        return x, -tail, x
    if i > 0 and j == 0 and i <= c + 1:
        x = coef(d, p) - coef(m, p)
        return x, -coef(m, p), x
    if i == 0 and j > k:
        return 0, 0, coef(d, j - c + 1)
    if i > 0 and j > 0 and k == 0:
        return 0, 0, coef(d, j - c + 1) - coef(d, i - c if j >= c else j - c)
    return 0, 0, 0


def angle(c, ds):
    d, m = coefficients(ds)
    ratios = [Fraction(d[0]), Fraction(d[1], d[0] - 1)]
    if len(d) - 1 <= c + 1:
        ratios.append(Fraction(prod(ds)))
    return 1 / (min(ratios) - 1)


def test(n, ds):
    c = n - sum(ds)
    theta = angle(c, ds)
    check(0 < theta <= 1, (n, ds, theta))
    rays = set()
    count = 0
    for diagonal in (False, True):
        for code, poly in polynomials(n, 2 * c - int(diagonal)):
            count += 1
            found = direct(n, ds, poly, diagonal)
            guess = table(c, ds, code, diagonal)
            data = (n, ds, diagonal, code, found, guess)
            check(found == guess, data)
            a, b, v = found
            check(min(a, v) >= b >= -theta * min(a, v), data)
            if a == v and a > 0:
                rays.add(Fraction(b, a))
            if a == b == 0 and v > 0:
                rays.add("axis")
    check({"axis", -theta, Fraction(1)} <= rays, (n, ds, theta, rays))
    return count


def main():
    count = trials = 0
    for length in range(1, 5):
        for ds in combinations_with_replacement(range(2, 8), length):
            for c in range(2, 9):
                n = sum(ds) + c
                if n - length <= 4:
                    continue
                count += test(n, ds)
                trials += 1
            first.cache_clear()
            schubert.cache_clear()
    print(trials, "dimension and degree lists,", count, "Schubert matrices")
    for d, c in product(range(2, 61), range(2, 61)):
        th = angle(c, (d,))
        if c >= d - 2:
            check(th == Fraction(1, d - 1), (c, d, th))
    for ds in [(5,), (2, 4), (3, 3)]:
        print("n = 10", ds, "sharp theta", angle(10 - sum(ds), ds))


if __name__ == "__main__":
    main()
