"""Exact finite tests for the trace obstruction and a growing Euler quotient."""

from collections import Counter
from random import Random


def valuation(x, p, cap):
    if not x:
        return cap
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def trace(p, k, exponent):
    if k == 0:
        return 1
    a, b = p**k, p**(k-1)
    return a * (exponent % a == 0) - b * (exponent % b == 0)


def fourier_matrix(p, j):
    # One row per cyclic coefficient, one column per power-basis element.
    basis = [(0, 0)]
    for k in range(1, j+1):
        basis += [(k, a) for a in range((p-1)*p**(k-1))]
    assert len(basis) == p**j
    return [[trace(p, k, a-i) for k, a in basis] for i in range(p**j)]


def smith_image(matrix, p, j):
    """Cyclic exponents of the image modulo p^j, by minimum-valuation pivots."""
    m = p**j
    n = len(matrix)
    a = [[x % m for x in row] for row in matrix]
    v = [valuation(x, p, j) for x in range(m)]
    image = Counter()
    for t in range(n):
        power, i, l = min((v[a[i][l]], i, l) for i in range(t, n)
                          for l in range(t, n))
        if power == j:
            break
        image[j-power] += 1
        a[t], a[i] = a[i], a[t]
        for row in a:
            row[t], row[l] = row[l], row[t]
        pivot = p**power
        scale = pow(a[t][t] // pivot, -1, m)
        a[t] = [x*scale % m for x in a[t]]
        assert a[t][t] == pivot
        for i in range(t+1, n):
            coeff, rem = divmod(a[i][t], pivot)
            assert rem == 0
            if coeff:
                a[i] = [(x-coeff*y) % m for x, y in zip(a[i], a[t])]
            assert not a[i][t]
        # Entries to the right of the pivot are multiples of it, so
        # column operations remove them without changing the lower block.
        assert all(x % pivot == 0 for x in a[t][t:])
    return image


def check_trace(p, height):
    rng = Random(912761 + p)
    matrices = [fourier_matrix(p, j) for j in range(height+1)]
    for j, matrix in enumerate(matrices):
        expected = Counter({j: 1}) if j else Counter()
        for k in range(1, j):
            expected[j-k] += p**k - p**(k-1)
        assert smith_image(matrix, p, j) == expected
        # Inverse Fourier transform of t^l has Kronecker coefficients.
        m = p**j
        for l in range(m):
            assert all(sum(trace(p, k, l-i) for k in range(j+1))
                       == m*(l == i) for i in range(m))
    for delay in range(height+1):
        for _ in range(5):
            coeff = [p**delay * rng.randrange(p**height) for _ in range(p**height)]
            prev = []
            N = None
            for j, matrix in enumerate(matrices):
                vec = [sum(x*y for x, y in zip(row, coeff)) for row in matrix]
                # A new trace term changes each value by a multiple of p^(j-1).
                if prev:
                    assert all((x-prev[i % len(prev)]) % p**(j-1) == 0
                               for i, x in enumerate(vec))
                for k in range(j):
                    assert all((x-vec[i % (p**k)]) % (p**(k+1)) == 0
                               for i, x in enumerate(vec))
                order_exp = j - min(j, min(valuation(x, p, j) for x in vec))
                if N is None and order_exp:
                    N = j
                assert order_exp == (0 if N is None else j-N+1)
                prev = vec
    print(f"p={p}, heights 0..{height}: Smith images, Fourier inversion, growth verified")


def cyclic_product(x, y, modulus):
    # Pairs (u,v) denote u+v*zeta in Z[zeta_3].
    m = len(x)
    a, b = [0]*m, [0]*m
    for i, (u, v) in enumerate(x):
        for j, (r, s) in enumerate(y):
            h = (i+j) % m
            a[h] += u*r-v*s
            b[h] += u*s+v*r-v*s
    return [(u % modulus, v % modulus) for u, v in zip(a, b)]


def numerator(alpha, beta, m, twisted):
    # (1-beta^m) U(t) or (1-beta^m) U(zeta*t). Here 3 divides m.
    z = [(1, 0), (0, 1), (-1, -1)]
    out = []
    for i in range(m):
        u = (beta-alpha) * beta**((i-1) % m)
        if i == 0:
            u += 1-beta**m
        r, s = z[i % 3 if twisted else 0]
        out.append((r*u, s*u))
    return out


def check_euler(alpha, beta, height):
    N = valuation(beta-alpha, 3, 100)
    assert valuation(1-alpha, 3, 100) == valuation(1-beta, 3, 100) == 1
    assert N >= 2
    for j in range(1, height+1):
        m = 3**j
        q = (1-beta**m)*(1-alpha**m)
        amax = max(0, j-N+1)
        precision = valuation(q, 3, 100)*3**(amax+1) + 2*N + 10
        modulus = 3**precision
        w = cyclic_product(numerator(alpha, beta, m, True),
                           numerator(beta, alpha, m, False), modulus)
        found = []
        for a in range(amax+1):
            w = cyclic_product(cyclic_product(w, w, modulus), w, modulus)
            q = pow(q, 3, modulus)
            den = valuation(q, 3, precision)
            assert den < precision
            # For the basis 1,pi the two terms have opposite valuation parity.
            values = []
            for i, (u, v) in enumerate(w):
                const = (u+v-q*(i == 0)) % modulus
                val = min(2*valuation(const, 3, precision),
                          2*valuation(v, 3, precision)+1)
                values.append(val - 2*den)
            least = min(values)
            assert least < 2*(precision-den)  # the minimum is exact
            assert least == 2*(N+a-j)+1
            assert (least >= 3) == (j < N+a)
            found.append(least)
        print(f"alpha={alpha}, beta={beta}, j={j}: min pi-valuations by power {found}")


if __name__ == "__main__":
    check_trace(3, 4)
    check_trace(5, 3)
    check_trace(7, 2)
    check_euler(4, 13, 4)
    check_euler(4, 31, 4)
