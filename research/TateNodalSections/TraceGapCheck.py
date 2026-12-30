"""Exact illustration of the dense trace obstruction in primitive rank 183.

This verifies the polynomial choices and trace-word obstruction separately.
It makes no assertion that the constructed polynomial occurs at an actual
Frobenius of a specific number-field variety.
"""
from fractions import Fraction
from math import gcd, isqrt, prod


def check(c, *data):
    if not c:
        raise ArithmeticError(data)


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def lucas_lehmer(e):
    check(prime(e) and e > 2)
    p = 2**e-1
    x = 4
    for _ in range(e-2):
        x = (x*x-2) % p
    check(x == 0)
    return p


def split_reduction(s, p):
    check(prime(p))
    yes, no = [], []
    for y in range(p):
        side = pow(y*y-4, (p-1)//2, p)
        if side == 1:
            yes.append(y)
        if side == p-1:
            no.append(y)
    roots = yes[:s-1]+no[:1]
    check(len(roots) == s == len(set(roots)))
    f = [1]
    for y in roots:
        f = [(v-y*w) % p for v, w in zip(f+[0], [0]+f)]
    for y in roots:
        h = 0
        for a in f:
            h = (y*h+a) % p
        check(h == 0)
    return f


def irreducible_reduction(s, p):
    check(s == 7*13 and p == 547 and prime(p) and p-1 == 2*3*7*13)
    c = next(i for i in range(2, p) if all(pow(i, (p-1)//h, p) != 1 for h in (2, 3, 7, 13)))
    # Every root x of x^91 = c has order 91*(p-1).
    # Its degree is the order of p modulo this number.
    M = s*(p-1)
    check(next(j for j in range(1, s+1) if pow(p, j, M) == 1) == s)
    return [1]+[0]*(s-1)+[-c % p]


def chebyshev(s):
    # U_s(Y/2), monic, largest coefficient first.
    f, g = [1], [1, 0]
    for _ in range(2, s+1):
        f, g = g, [a-b for a, b in zip(g+[0], [0, 0]+f)]
    return g


def crt(moduli, values):
    M = prod(moduli)
    return sum(v*(M//m)*pow(M//m, -1, m) for v, m in zip(values, moduli)) % M


def polynomial():
    # Jacobian-ring dimensions for d=4, m=6. The primitive Hodge slopes
    # are 1, 2, 3 with these multiplicities.
    poly = [1]
    for _ in range(6):
        poly = [sum(poly[j-k] for k in range(3) if 0 <= j-k < len(poly))
                for j in range(len(poly)+2)]
    h = [poly[j] for j in (2, 6, 10)]
    check(h == [21, 141, 21])
    s = (sum(h)-1)//2
    q = lucas_lehmer(127)
    check(s == 91)
    f = chebyshev(s)
    moduli = [25, 49, 547, 191]
    targets = [f, f, irreducible_reduction(s, 547), split_reduction(s, 191)]
    M = prod(moduli)
    # The reference polynomial is separable mod 5 and 7, and its
    # endpoint values are units: 2(s+1) is prime to each.
    check(gcd(2*(s+1), 5*7) == 1)
    B = [Fraction(1)]
    err = Fraction(0)
    for j in range(1, s+1):
        w = min(j, h[0])
        denom = q**w
        vals = [(t[j]-f[j])*denom for t in targets]
        a = crt(moduli, vals)
        if not a % q:
            a += M
        check(a % q != 0 and a < 2*M)
        B.append(Fraction(f[j]*denom+a, denom))
        check(B[j].denominator == denom)
        err += abs(B[j]-f[j])*2**(s-j)
        for m, t in zip(moduli, targets):
            check((B[j].numerator-t[j]*B[j].denominator) % m == 0)
    # At Y=2*cos((j+1/2)*pi/(s+1)), j=0,...,s, the reference values
    # alternate in sign and have modulus >= 1. This bound proves the
    # perturbed polynomial has all s roots distinct in (-2,2).
    check(0 < err < Fraction(1, 100))
    # q^2 times each reciprocal root is integral.
    for j, b in enumerate(B):
        check((b*q**(2*j)).denominator == 1)
    print("quartic fourfold", h, "pair degree", s, "q = 2^127-1")
    print("coefficient moduli", moduli, "M", M, "uniform perturbation < 1/100")
    print("normalized slopes via denominators", -1, 0, 1,
          "irreducible pair action and one independent inversion")


def two_letters():
    # Each letter in each system is a 3/5,4/5 rotation in a coordinate
    # plane. In the first system take (0,i) for 1<=i<=182. In the second
    # replace the last plane by (0,1). Each system has the extra ambient line.
    A = [(0, i) for i in range(1, 183)]
    B = A[:-1]+[A[0]]
    fixed = [184-len(set().union(*w)) for w in (A, B)]
    check(fixed == [1, 2])

    def rotation(pair):
        i, j = pair
        M = {(k, k): 5 for k in range(184)}
        M[i, i] = M[j, j] = 3
        M[i, j], M[j, i] = 4, -4
        return M

    def trace(a, b):
        U, V = rotation(a), rotation(b)
        return Fraction(sum(c*V.get((j, i), 0) for (i, j), c in U.items()), 25)

    x = [trace(w[0], w[-1]) for w in [A, B]]
    check(x[0] != x[1])
    print("184-dimensional matrix control: fixed ranks", fixed, "product traces", *x)


if __name__ == "__main__":
    polynomial()
    two_letters()
