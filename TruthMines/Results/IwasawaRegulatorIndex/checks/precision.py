"""Independent finite-matrix checks for one and two weights and the finite term."""

from math import factorial


def vp(p, n):
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def d(p, i):
    return i+vp(p, factorial(i))


def C(p, a):
    return sum(max(0, a-d(p, j)) for j in range(a))


def J(p, a):
    return sum(d(p, j) <= a for j in range(a+1))


def C2(p, a):
    return sum(max(0, a-d(p, i)-d(p, j)) for i in range(a) for j in range(a))


def length(p, a, matrix):
    """Base-p log of the order of the column image over Z/p^a."""
    m = p**a
    A = [[x % m for x in row] for row in matrix]
    s = 0
    while A and A[0]:
        v, i, j = min(((vp(p, x), i, j)
                       for i, row in enumerate(A) for j, x in enumerate(row) if x),
                      default=(a, 0, 0))
        if v == a:
            break
        s += a-v
        A[0], A[i] = A[i], A[0]
        for row in A:
            row[0], row[j] = row[j], row[0]
        unit = pow(A[0][0]//(p**v), -1, m)
        w = [unit*x % m for x in A[0]]
        A = [[(x-y*(r[0]//(p**v))) % m for x, y in zip(r[1:], w[1:])]
             for r in A[1:]]
    return s


def control():
    for p in (3, 5, 11):
        for a in range(1, 19):
            # A freely generated family and the nonfree ideal (p,X).
            # The latter evaluates into pZp. Divide by p to measure
            # precisely in the primitive specialized lattice.
            xs = [pow(1+p, (p-1)*i, p**(a+1))-1 for i in range(1, a+3)]
            mat = [[pow(x, j, p**(a+1)) for j in range(a+1)] for x in xs]
            assert length(p, a, mat) == C(p, a)
            bad = [[1]+[v//p for v in row[1:]] for row in mat]
            assert length(p, a, bad) == C(p, a)+J(p, a)-1
            assert C(p, a+1)-C(p, a) == J(p, a)
    for a in range(1, 9):
        print("precision", a, "quintic degree exponents",
              16*C(3, a), 16*C(3, a)+4*(J(3, a)-1))


def varying():
    # L= (p^2,X). Its evaluations are pZp away from y=0 mod p and
    # p^2 Zp on that ball. Thus its mean colength is 1+1/p.
    p = 3
    dev = []
    for a in range(1, 48):
        cut = a+4
        m = p**(a+2)
        rows = []
        for y in range(3*cut):
            x = p*y
            e = 2 if not y % p else 1
            rows.append([p**(2-e)]+[pow(x, j, m)//(p**e) for j in range(1, a+2)])
        ell = length(p, a, rows)
        dev.append(p*(ell-C(p, a))-(p+1)*J(p, a))
    assert max(map(abs, dev)) <= 12
    print("varying lattice test, three times the bounded remainder:", min(dev), max(dev))


def bivariate():
    for a in range(1, 9):
        m = 3**a
        pairs = [(i, j) for i in range(a) for j in range(a-i)]
        # Real admissible pairs of weights in each parity. Use a common
        # lower n so the displayed grid is rectangular.
        for eps in range(2):
            rows = []
            for k in range(1, a+1):
                y = pow(4, k, m)-1
                for t in range(a):
                    n = 2*a+2+2*t+eps
                    x = pow(4, n-eps, m)-1
                    rows.append([pow(x, i, m)*pow(y, j, m) for i, j in pairs])
            assert length(3, a, rows) == C2(3, a)
        print("precision", a, "two-variable exponent", 32*C2(3, a))
    assert [32*C2(3, a) for a in (1, 2, 3)] == [32, 128, 320]


def cusp():
    p = 11
    # Delta = q * product (1-q^j)^24.
    coeffs = [1]+[0]*3
    for j in range(1, 4):
        for _ in range(24):
            for t in range(3, j-1, -1):
                coeffs[t] -= coeffs[t-j]
    assert coeffs[:3] == [1, -24, 252]
    a, b = [coeffs[q-1]**2-4*q**11 for q in (2, 3)]
    assert pow(a, 5, p) == p-1 and vp(p, b) == 1
    print("Delta at 2 and 3, discriminants modulo 121:", a % 121, b % 121)


if __name__ == "__main__":
    control()
    varying()
    bivariate()
    cusp()
