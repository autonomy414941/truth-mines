"""Independent, exact arithmetic for Theorem 6. Standard Python 3.10+.

No floating point. The last test computes (p*P1/P2)^p in the cyclic group
ring BEFORE dividing by p^p. It does not substitute the simplified class
representative used in the proof.
"""

from math import isqrt, prod


P = 11
QS = (30097, 38083)
TAU = (3695903401368542740970546, 7438826921539965668118332)
ROOT = (10, 3)


def prime(q):
    return q > 1 and all(q % i for i in range(2, isqrt(q) + 1))


def integer_square(f):
    """Truncated square using balanced Kronecker substitution, no carries."""
    n = len(f)
    bound = sum(abs(x) for x in f) ** 2
    width = (bound.bit_length() + 8) // 8
    half = 1 << (8 * width - 1)
    assert bound < half
    bias = half.to_bytes(width, "little")
    digits = b"".join((half + a).to_bytes(width, "little") for a in f)
    z = int.from_bytes(digits, "little") - int.from_bytes(bias * n, "little")
    out = z*z + int.from_bytes(bias * (2*n), "little")
    slots = out.to_bytes(2 * width * n, "little")
    return [int.from_bytes(slots[j:j+width], "little") - half for j in range(0, n*width, width)]


def tau_coeffs(n):
    f = [0] * n
    for i in range(isqrt(2*n) + 1):
        j = i*(i+1)//2
        if j < n:
            f[j] = (-1)**i * (2*i + 1)
    for _ in range(3):
        f = integer_square(f)
    return [0] + f


def hensel(value, a, det, p, precision):
    """Lift a simple root of Y^2-aY+det."""
    x = value
    assert (x*x - a*x + det) % p == 0
    for k in range(2, precision + 1):
        m = p**k
        x = (x - (x*x - a*x + det)*pow(2*x - a, -1, m)) % m
        assert (x*x - a*x + det) % m == 0
    return x


def eigenvalues(q, tr, n, precision):
    m = P**precision
    lam = pow(4, P**(precision-1), m)
    assert pow(lam, 5, m) == 1 and lam % 1331 == 1170
    return [(hensel(r, tr, q**11, P, precision)*lam*pow(q, -n, m)) % m for r in (3, 4)]


def modular_inputs():
    assert all(prime(q) for q in (*QS, 23, 191, P))
    tau = tau_coeffs(max(QS))
    assert (tau[2], tau[7]) == (-24, -16744)
    assert tuple(tau[q] for q in QS) == TAU
    print(f"Exact tau values at {QS}: {TAU}")
    assert (tau[2]**2 - 4*2**11) % P == 7 and pow(7, 5, P) == P-1
    for j, (q, tr) in enumerate(zip(QS, TAU)):
        assert q % 1331 == 815 and q % 121 != 1
        assert pow(q, 38, 191) == 49 and pow(49, 5, 191) == 1
        roots = [x for x in range(1331) if (x*x-tr*x+q**11) % 1331 == 0]
        assert set(roots) == ({872, 1181}, {751, 455})[j]
        assert {r % 121 for r in roots} == {25, 92}
        assert tr % 1331 == (722, 1206)[j]
        assert eigenvalues(q, tr, 7, 3)[0] == (562, 78)[j]
        print(f"q={q}, tau mod 1331 = {tr % 1331}, roots = {roots}")
    assert [(pow(x, 10, 121)-1)//P for x in (25, 92)] == [3, 8]
    for n in range(11):
        a, b = [eigenvalues(q, tr, n, 3) for q, tr in zip(QS, TAU)]
        assert a[0] % P == b[0] % P == 1 and a[1] % P == b[1] % P != 1
        assert (a[0] - b[0]) % 121 == 0 and (a[0] - b[0]) % 1331 != 0
        assert (a[0] % 121 == 1) == (b[0] % 121 == 1) == (n == 1)
    # Every residual change of basis with both off-diagonal entries
    # nonzero gives a nonzero (1,1) commutator coefficient.
    for det in range(1, P):
        for product12 in range(1, P):
            assert (product12 * (3-8) * pow(det, -1, P)) % P


def crt(res, moduli):
    M = prod(moduli)
    return sum(r*(M//m)*pow(M//m, -1, m) for r, m in zip(res, moduli)) % M


def fixed_field():
    places = QS + (127601, 1163119)
    C = prod(places)
    A = 1 + 33*C
    B = 1 + C**11 * A
    assert A % 4 == 2 and B % 9 == 3 and B % 2 and A % 3
    assert A % 23 == 2 and B % 23
    moduli = [*places, 23**2]
    targets = [*ROOT, 6, 3, 23]
    roots = []
    for q, g in zip(places, targets):
        assert prime(q)
        assert all(pow(g, (q-1)//d, q) != 1 for d in range(2, q) if (q-1) % d == 0 and prime(d))
        assert C % q == 0 and A % q == B % q == 1
        roots.append(pow(g, (q-1)//11, q))
    assert roots == [25480, 35830, 25482, 656221]
    roots.append(next(r for r in range(2, 23**2, 23) if pow(r, 11, 23**2) == 1))
    # f(X) = 1 + (target-1)/11 sum_i (X/root)^i, then reduce mod Phi_11.
    coeff = [crt([(int(i == 0) + (t-1)*pow(11, -1, m)*pow(r, -i, m)) % m
                  for m, r, t in zip(moduli, roots, targets)], moduli) for i in range(11)]
    c = [(x - coeff[-1]) % prod(moduli) for x in coeff[:-1]]
    for m, r, t in zip(moduli, roots, targets):
        assert pow(r, 11, m) == 1 and r != 1
        for i in range(1, 11):
            assert sum(x * pow(r, i*j, m) for j, x in enumerate(c)) % m == (t if i == 1 else 1)
    print("c in basis (1,zeta,...,zeta^9):", c)
    print("All ten prime conditions at each of the five split rational primes hold.")


def cyclic(a, b, modulus):
    M = len(a)
    assert len(b) == M
    out = [0] * M
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i+j) % M] += x*y
    return [v % modulus for v in out]


def cyclic_power(a, n, modulus):
    y = [1] + [0]*(len(a)-1)
    while n:
        if n % 2:
            y = cyclic(y, a, modulus)
        a = cyclic(a, a, modulus)
        n //= 2
    return y


def factor_ratio(alpha, beta, M, modulus_exp, scaled):
    """p*(1-alpha*t)/(1-beta*t) for the near-1 pair, without p for the other."""
    p = P
    m = p**modulus_exp
    scale = p if scaled else 1
    divisor = p**3 if scaled else 1
    numer = scale*(beta-alpha)
    denom = (1 - pow(beta, M, m*divisor)) % (m*divisor)
    assert numer % divisor == denom % divisor == 0 and (denom//divisor) % p
    c = numer//divisor * pow(denom//divisor, -1, m) % m
    y = [c * pow(beta, (i-1) % M, m) % m for i in range(M)]
    y[0] = (y[0]+scale) % m
    return y


def cyclic_check(n):
    p = P
    M = p**2
    prec = p + 2
    mod = p**prec
    a, b = [eigenvalues(q, tr, n, prec+3) for q, tr in zip(QS, TAU)]
    first = factor_ratio(a[0], b[0], M, prec, True)
    other = factor_ratio(a[1], b[1], M, prec, False)
    D = cyclic(first, other, mod)
    # Check against both characteristic polynomials, without the root pairing.
    def euler(eig):
        return [1, -sum(eig), prod(eig)] + [0]*(M-3)
    assert cyclic(D, euler(b), mod) == [p*x % mod for x in euler(a)]
    dp = cyclic_power(D, p, mod)
    assert all(x % (p**p) == 0 for x in dp)
    A = [x // (p**p) for x in dp]  # (P1/P2)^p mod p^2
    assert sum(A) % p == 1
    # A(zeta*t)-A(t) fails p*pi divisibility. Each nonconstant
    # zeta^i - 1 is exactly pi times a unit for i prime to p.
    off = {A[i] % p for i in range(M) if i % p}
    assert len(off) == 1 and 0 not in off
    # For xi of order at most p the p terms at each residue cancel.
    # At order p^2 the vector is a multiple of Phi_(p^2) in t.
    for j in range(1, p):
        assert sum(A[j::p]) % p == 0
        assert len({x % p for x in A[j::p]}) == 1
    # At each quotient t^p = zeta^j the same cyclic sums are
    # divisible by p*pi: the extra factors sum all p roots or are all 1.
    assert all(sum(A[j::p]) % p == 0 for j in range(1, p))
    print(f"n={n}: all {M-p} prime-to-11 coefficients of (P1/P2)^11 equal {min(off)} mod 11")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    modular_inputs()
    fixed_field()
    for n in (7, 8, 10, 11, 18):
        cyclic_check(n)
