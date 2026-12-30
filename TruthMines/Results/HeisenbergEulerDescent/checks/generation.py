"""Compute the Euler span using direct formal logarithms, with no CAS.

The formal variable is pi in the ideal (pi)/(p*pi). Multiplying any
positive degree by p is zero, and pi^p is zero. The constant terms in
F_p[C_M] are used only as scalars on that ideal.
"""

from math import comb, factorial


def cyclic(a, b, p):
    M = len(a)
    assert M == len(b)
    v = [0] * M
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                v[(i + j) % M] += ai * bj
    return [x % p for x in v]


def power(a, k, p):
    y = [1] + [0] * (len(a) - 1)
    while k:
        if k % 2:
            y = cyclic(y, a, p)
        a = cyclic(a, a, p)
        k //= 2
    return y


def polynomials(p):
    """All alpha in F_(p^2) except 0,1, using trace and norm."""
    d = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    seen = set()
    for a in range(p):
        for b in range(p):
            if b == 0 and a in (0, 1):
                continue
            # alpha = a + b sqrt(d), Frobenius negates sqrt(d).
            q = [1, -2 * a, a * a - d * b * b, 0, 0]
            P = tuple(cyclic(q, q, p))
            assert sum(P) % p
            seen.add(P)
    assert len(seen) == (p * p + p - 4) // 2
    return sorted(seen)


def formal_mul(a, b, p):
    """Product of two positive-degree pi-polynomials modulo pi^p."""
    M = len(a[0])
    out = [[0] * M for _ in range(p)]
    for i in range(1, p):
        for j in range(1, p - i):
            row = cyclic(a[i], b[j], p)
            out[i + j] = [(x + y) % p for x, y in zip(out[i + j], row)]
    return out


def logs(P, p, N):
    """Directly divide P((1+pi)t)-P(t) by P(t), then take the truncated log."""
    M = p**N
    den = [0] * M
    diff = [[0] * M for _ in range(p)]
    for i, a in enumerate(P):
        den[i % M] += a
        for k in range(1, p):
            diff[k][i % M] += a * comb(i, k)
    inv = [(a * pow(sum(P), -1, p)) % p for a in power(den, M - 1, p)]
    assert cyclic(den, inv, p) == [1] + [0] * (M - 1)
    h = [cyclic(r, inv, p) for r in diff]
    log = [[0] * M for _ in range(p)]
    term = h
    for k in range(1, p):
        coeff = (-1) ** (k + 1) * pow(k, -1, p)
        log = [[(x + coeff * y) % p for x, y in zip(r, s)] for r, s in zip(log, term)]
        if k + 1 < p:
            term = formal_mul(term, h, p)

    # Change from pi to v=log_tr(1+pi) by substituting pi=exp_tr(v)-1.
    mat = [[0] * M for _ in range(p)]
    pi = [0] + [pow(factorial(k), -1, p) for k in range(1, p)]
    col = pi
    for k in range(1, p):
        for j in range(k, p):
            mat[j] = [(x + col[j] * y) % p for x, y in zip(mat[j], log[k])]
        col = [sum(col[i] * pi[j - i] for i in range(j + 1)) % p for j in range(p)]
    if N:
        for k in range(1, p):
            # Independent cross-check of the logarithmic derivative identity.
            assert all((factorial(k) * x - pow(i, k - 1, p) * y) % p == 0
                       for i, (x, y) in enumerate(zip(mat[k], mat[1])))
    return mat


def substitute(f, e, p):
    M = len(f)
    g = [0] * M
    for i, x in enumerate(f):
        g[e * i % M] += x
    return [x % p for x in g]


def basis(rows, p, upper):
    pivots = {}
    for r in rows:
        v = r[:]
        for i in range(len(v)):
            if v[i] % p:
                if i not in pivots:
                    pivots[i] = [(x * pow(v[i], -1, p)) % p for x in v]
                    break
                z = v[i]
                v = [(x - z * y) % p for x, y in zip(v, pivots[i])]
        if len(pivots) == upper:
            break
    return list(pivots.values())


def root_projection(f, p):
    # Impose Phi_M(t)=0 without changing the independent v-coordinate.
    M = len(f)
    if M == 1:
        return f[:]
    m = M // p
    return [(f[i] - f[M - m + i % m]) % p for i in range(M - m)]


def check_moments(f, p, N, k):
    for h in range(1, N + 1):
        step = p ** (N - h)
        assert sum(x * pow(i // step, 1 - k, p) for i, x in enumerate(f)
                   if i % step == 0 and (i // step) % p) % p == 0


def check(p, N):
    M = p**N
    data = [logs(P, p, N) for P in polynomials(p)]
    ranks = []
    joint = []
    for k in range(1, p):
        def rows():
            for v in data:
                for e in range(M):
                    yield substitute(v[k], e, p)

        for f in rows():
            check_moments(f, p, N, k)
        spans = basis(rows(), p, M)
        ranks.append(len(spans))
        projected = basis((root_projection(r, p) for r in spans), p, M)
        joint.append(len(spans) - len(projected))
    assert ranks == [M - N] * (p - 1)
    expected = [M // p - int(k == 1 and N > 0) for k in range(1, p)]
    assert joint == expected
    if M * (p - 1) <= 110:
        # Also compute without projecting onto individual center weights.
        def all_rows():
            for v in data:
                for c in range(1, p):
                    for e in range(M):
                        yield [x * pow(c, k, p) % p for k in range(1, p)
                               for x in substitute(v[k], e, p)]

        assert len(basis(all_rows(), p, M * (p - 1))) == sum(ranks)
    print(f"p={p} N={N}: rank per weight {ranks[0]}, roots leave {joint}")


def check_character_moment(p):
    L = p**2 - 1
    s = [(pow(i, p - 1, p**2) - 1) // p % p if i % p else 0 for i in range(1, L + 1)]
    # Coefficients as a cyclic vector starting with the constant term.
    s = s[-1:] + s[:-1]
    values = [(s[i] - s[i - p] + s[i * p % L] - s[(i - 1) * p % L]) % p for i in range(L)]
    assert values[p + 1] == p - 2 and sum(values) % p == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for p, N in [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (5, 1), (5, 2), (7, 2)]:
        check(p, N)
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        check_character_moment(p)
    print("Level-two Fermat quotient coefficient verified for all odd primes through 47.")
