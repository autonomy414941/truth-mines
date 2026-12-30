"""Exact checks of Theorem 7 using the level-one Eisenstein series identity."""

import sys

sys.dont_write_bytecode = True
from unramified import cyclic, cyclic_power, hensel, prime  # noqa: E402


P = 11
QS = (127601, 1163119)
TRACES = (3537507424097822678729947602, -1808957821715535033766095605170480)


def tau_at_primes():
    # E12 - E6^2 = (1008*756/691) Delta. The two smaller primes are
    # independent checks against the triple product in unramified.py.
    n = max(QS)
    sigma = [1] * (n + 1)
    for d in range(2, n + 1):
        term = d**5
        for j in range(d, n + 1, d):
            sigma[j] += term
    primes = (2, 5, 30097, 38083, *QS)
    expected = (-24, 4830, 3695903401368542740970546, 7438826921539965668118332, *TRACES)
    for q, trace in zip(primes, expected):
        assert prime(q)
        c = sum(sigma[i] * sigma[q-i] for i in range(1, q))
        v = 65*(1 + q**11) + 691*sigma[q] - 691*252*c
        assert v == 756*trace
        print(f"tau({q}) = {trace}")


def cmul(x, y, m):
    # The unramified quadratic ring: i^2 = -1
    a, b = x
    c, d = y
    return ((a*c - b*d) % m, (a*d + b*c) % m)


def cpower(x, n, m):
    v = (1, 0)
    while n:
        if n % 2:
            v = cmul(v, x, m)
        x = cmul(x, x, m)
        n //= 2
    return v


def eigen(q, trace, precision):
    p = P
    m = p**precision
    D = trace*trace - 4*q**11
    assert D % (p*p) == 0 and D//(p*p) % p == 7
    # Square root congruent to 2*i of D/121, using a real Hensel lift for its i part.
    im = hensel(2, 0, D//(p*p), p, precision)
    a, b = trace*pow(2, -1, m) % m, im*p*pow(2, -1, m) % m
    assert cmul((a, b), (a, -b), m) == (pow(q, 11, m), 0)
    assert a % 121 == 1 and b % 121 == 11
    return a, b


def check_inputs():
    assert [q % 1331 for q in QS] == [1156]*2
    assert [pow(q, 11, 14641) for q in QS] == [3389]*2
    assert [t % 14641 for t in TRACES] == [7262, 1938]
    assert [(t*t - 4*q**11) % 14641 for q, t in zip(QS, TRACES)] == [847, 8833]
    a, b = [eigen(q, t, 4) for q, t in zip(QS, TRACES)]
    assert (b[0]-a[0]) % 1331 == 0 and (b[1]-a[1]) % 121 == 0
    delta = (b[1]-a[1])//121 % 11
    assert delta and (QS[0]-1)//11 % 11 == 6
    print(f"Residues a = i, delta = {delta}i, b = 6")
    # Cayley-Hamilton reduction of Frobenius at 2 to the 120th power.
    a, b = 1, 0
    for _ in range(120):
        a, b = (-2**11*b) % 121, (a-24*b) % 121
    assert (a, b) == (78, 77) and pow(2, 120, 121) == 56
    assert ((-24)**2-4*2**11) % 11 == 7 and (4830**2-4*5**11) % 11 == 3
    assert pow(7, 5, 11) == 10 and pow(3, 5, 11) == 1
    return delta


def criterion(d, u):
    return sum(2*m*m*pow(m*m+u*u, -1, 11) for m in range(d, 0, -2) if m % 11) % 11


def check_table():
    expected = [[2, 1, 7, 9, 4, 6], [4, 5, 5, 10, 10, 2], [6, 1, 9, 5, 8, 3],
                [8, 10, 4, 1, 9, 7], [10, 5, 5, 5, 5, 5]]
    assert [[criterion(d, u) for u in range(6)] for d in range(1, 10, 2)] == expected
    for u in range(1, 11):
        assert all((criterion(d+11, u)-criterion(d, u)) % 11 == 5 for d in range(121))
        assert sum(criterion(d, u) != 0 for d in range(1, 122)) == 110
    assert criterion(4, 3) == 0
    print("All odd degrees through 9 pass the nonvanishing test. Counts = 110/121 at unit weights.")


def eig_pair(q, trace, d, r, n, prec):
    m = P**prec
    a, b = eigen(q, trace, prec)
    lamb = cmul(cpower((a, b), d-r, m), cpower((a, -b), r, m), m)
    return cmul(lamb, (pow(q, -n, m), 0), m)


def scaled_ratio(a, b, prec):
    # All calculations below are at M=p^2 with the same Frobenius t.
    p = P
    m = p**prec
    large = m*p**3
    u, v = cpower(b, p*p, large)
    assert (1-u) % p**3 == v % p**3 == 0
    x, y = (1-u)//p**3, -v//p**3
    r = pow(x*x+y*y, -1, m)
    assert all((j-i) % p**2 == 0 for i, j in zip(a, b))
    c = cmul(((b[0]-a[0])//(p*p), (b[1]-a[1])//(p*p)), (r*x, -r*y), m)
    f = [(0, 0)] * (p*p)
    for i in range(1, p*p+1):
        f[i % (p*p)] = c
        c = cmul(c, b, m)
    f[0] = ((f[0][0]+p) % m, f[0][1])
    # Direct multiplication by (1-bt) must give p(1-at).
    for i, z in enumerate(f):
        w = cmul(b, f[i-1], m)
        actual = ((z[0]-w[0]) % m, (z[1]-w[1]) % m)
        target = ((p, 0) if i == 0 else
                  ((-p*a[0] % m, -p*a[1] % m) if i == 1 else (0, 0)))
        assert actual == target
    return [x for x, _ in f], [y for _, y in f]


def check_cyclic(d, n, delta):
    p, M = P, P*P
    prec = p+1+d
    m = p**prec
    out = [1] + [0]*(M-1)
    for r in range(d//2+1):
        a, b = [eig_pair(q, t, d, r, n, prec+3) for q, t in zip(QS, TRACES)]
        re, im = scaled_ratio(a, b, prec)
        if d == 2*r:
            assert not any(im)
            v = re
        else:
            # Multiply by the conjugate eigenvalue factor directly.
            v = [(x+y) % m for x, y in zip(cyclic(re, re, m), cyclic(im, im, m))]
        out = cyclic(out, v, m)
    assert all(x % p**d == 0 for x in out)
    # pU in the proof of Theorem 7. Computing the full power checks
    # the coefficient criterion independently of the trace formula.
    up = [x//p**d for x in out]
    a = cyclic_power(up, p, p**(p+1))
    assert all(x % p**p == 0 for x in a)
    a = [x//p**p for x in a]
    assert sum(a) % p == 1
    off = {a[i] for i in range(M) if i % p}
    assert off == {-delta * criterion(d, 6*n) % p}
    assert all(sum(a[j::p]) % p == 0 for j in range(1, p))
    print(f"d={d}, n={n}: direct cyclic calculation gives {min(off)} mod 11")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tau_at_primes()
    delta = check_inputs()
    check_table()
    for d, n in [(1, 7), (3, 18), (3, 22), (5, 29), (7, 40), (9, 51), (4, 27), (6, 35)]:
        check_cyclic(d, n, delta)
