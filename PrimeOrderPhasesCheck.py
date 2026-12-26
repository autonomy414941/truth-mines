"""Small independent checks for PrimeOrderPhases.md. Python 3 and SymPy."""
from cmath import exp, pi
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod, sqrt
from sympy import Matrix, primerange, primitive_root


def residue_table(p, ell, a):
    g = int(primitive_root(p))
    exponents = {pow(g, k, p): k for k in range(p - 1)}
    return [0] + [exp(2j*pi*((a*exponents[x]) % ell)/ell) for x in range(1, p)]


def gauss(values, j):
    n = len(values)
    return sum(x**j * exp(2j*pi*i/n) for i, x in enumerate(values))/sqrt(n)


def gauss_tests():
    count = 0
    for ell, p, q in [(3, 7, 13), (5, 11, 31), (7, 29, 43)]:
        for a in range(1, ell):
            for b in range(1, ell):
                u, v = residue_table(p, ell, a), residue_table(q, ell, b)
                uv = [u[i % p]*v[i % q] for i in range(p*q)]
                for j in range(1, (ell+1)//2):
                    lhs = gauss(uv, j)
                    cross = (u[q % p]*v[p % q])**j
                    rhs = gauss(u, j)*gauss(v, j)*cross
                    assert abs(lhs-rhs) < 1e-10 and abs(abs(lhs)-1) < 1e-10
                    count += 1
    return count


def centered_ranks():
    count = 0
    for ell in primerange(3, 90):
        r = (ell-1)//2
        # Twice ell times the type on one representative of each conjugate pair.
        B = Matrix(r, r, lambda i, j: 2*(((i+1)*(j+1)) % ell)-ell)
        assert B.det(method="domain-ge") != 0
        count += 1
    return count


def sieve_weights():
    count = 0
    for d in (1, 2, 4, 6, 10):
        for z in (13, 37, 130, 500):
            primes = [p for p in (7, 11, 13, 17, 19, 23, 29) if p <= z]
            mu = {}
            for j in range(len(primes)+1):
                for seq in combinations(primes, j):
                    n = prod(seq)
                    if n <= z:
                        mu[n] = (-1)**j

            def g(n):
                return prod((Fraction(d, p+d) for p in primes if n % p == 0),
                            start=Fraction(1))

            h = {n: Fraction(d**sum(n % p == 0 for p in primes), n) for n in mu}
            G = sum(h.values())
            weights = {n: mu[n]*h[n]/g(n)/G *
                       sum(h[t] for t in mu if n*t <= z and gcd(n, t) == 1)
                       for n in mu}
            assert weights[1] == 1
            assert max(map(abs, weights.values())) == 1
            assert sum(weights[i]*weights[j]*g(lcm(i, j))
                       for i in mu for j in mu) == 1/G
            count += 1
    return count


if __name__ == "__main__":
    print("Gauss factorization:", gauss_tests())
    print("Centered type ranks:", centered_ranks())
    print("Exact Selberg weights:", sieve_weights())
