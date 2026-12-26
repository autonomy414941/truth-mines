"""Arithmetic checks for TraceAxis.md. Python 3 and SymPy."""
from cmath import exp, pi
from math import gcd, prod
from sympy import divisors, factorint, mobius


def transform(g, b, D, a, k):
    inv = pow(b, -1, g)
    phases = [exp(2j*pi*i/g) for i in range(g)]
    zs = [(i, pow(i, -1, g)) for i in range(g) if gcd(i, g) == 1]
    return sum(phases[(inv * (D * pow(x, k, g) * z + a*a*zinv)) % g]
               for x in range(g) for z, zinv in zs) / g


def bad():
    count = 0
    for k in (3, 5, 7):
        for c in range(1, 92):
            for D, a in ((2, 1), (1, 6), (9, 10), (25, -5)):
                g = prod(p**v for p, v in factorint(c).items()
                         if k*D*a % p == 0)
                b = c//g
                badpart = transform(g, b, D, a, k)
                full = transform(c, 1, D, a, k)
                assert abs(badpart * transform(b, g, D, a, k)-full) < 1e-8
                u = next(v for v in range(2, g+3) if gcd(v, g) == 1)
                assert abs(transform(g, b*pow(u, k, g), D, a, k)-badpart) < 1e-8
                count += 1
    return count


def shell():
    count = 0
    for M in (1, 6, 25, 35):
        for n in range(1, 400):
            terms = []
            for b in divisors(n):
                if any(v == 1 and M % p for p, v in factorint(b).items()):
                    continue
                x = n//b
                sf = sum(int(mobius(d)) for d in divisors(x)
                         if x % (d*d) == 0 and gcd(d, b*M) == 1)
                cp = sum(int(mobius(e)) for e in divisors(gcd(x, b*M)))
                if sf * cp:
                    terms.append((b, x, sf*cp))
            top = prod(p for p, v in factorint(n).items() if v == 1 and M % p)
            assert terms == [(n//top, top, 1)]
            count += 1
    return count


if __name__ == "__main__":
    print("Complete means and bad scaling:", bad())
    print("Full-index decomposition:", shell())
