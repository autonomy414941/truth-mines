"""Recompute the two auxiliary Frobenius tests and the odd-contact tests.

Uses the companion point counter. Every displayed value is exact.
"""
from fractions import Fraction as F
from math import isqrt, prod
from MirrorCheck import check, counts, chi, split_test


def square_sign(x, p):
    # Here only unit tests are requested.
    check(x.numerator % p and x.denominator % p)
    return chi(x.numerator*x.denominator, p)


def data(p, residues):
    c1, c2 = (counts(p, e, residues) for e in (1, 2))
    result = {}
    for t in residues:
        delta = chi(t**6-1, p)
        tr, tr2 = c1[t][1], c2[t][1]
        a = tr - delta
        b = (tr*tr - tr2)/2 - delta*a - 2
        D, P = a*a - 4*b, (4+b)**2-4*a*a
        signs = square_sign(D, 23), square_sign(P, 23)
        check(split_test(a, b) == 'pass')
        print(f"p={p}, t={t}: a={a}, b={b}, D={D}, P={P}, signs={signs}")
        result[t] = (D, P, signs)
    return result


def contact(t, p):
    return (t**6 - 1) % p == 0 and (t**6 - 1) % (p*p) != 0


def main():
    first = data(5, (2, 3))
    second = data(11, (7, 8))
    check(first[2] == first[3] == (F(3241, 625), F(108864, 15625), (-1, -1)))
    check(second[7] == (F(46480, 14641), F(5806080, 1771561), (-1, 1)))
    check(second[8] == (F(98464, 14641), F(4197825, 1771561), (1, 1)))
    # Also check degree four in F_23 by excluding all linear and quadratic roots.
    for a, b in [(F(-9, 25), F(-158, 125))]:
        A, B = [x.numerator * pow(x.denominator, -1, 23) % 23 for x in (a, b)]
        def mul(z, w):  # u^2 = -1 in F_23[u]/(u^2+1)
            x, y = z
            a, b = w
            return ((x*a-y*b) % 23, (x*b+y*a) % 23)
        def add(z, c):
            return (z[0]+c) % 23, z[1]
        check(chi(-1, 23) == -1)
        for i in range(23):
            for j in range(23):
                z = (i, j)
                y = (1, 0)
                for c in (-A, 2+B, -A, 1):
                    y = add(mul(y, z), c)
                check(y != (0, 0), "quartic became reducible", z)
    print("moving quartic at 5 has no root in the field with 529 elements")
    contacts = (7, 19, 43)
    for p in contacts:
        check(chi(3, p) == -1 and all(p % a for a in range(2, isqrt(p)+1)))
        v = []
        for t in (7, 8):
            if not contact(t, p):
                check((t**6 - 1) % p)
                v.append(0)
                continue
            v.append(1)
            # Lift the sixth root modulo p^2 without choices.
            roots = [u for u in range(t % p, p*p, p) if pow(u, 6, p*p) == 1]
            check(len(roots) == 1)
            zeta = roots[0]
            h = 6 * (zeta*pow(2, -1, p))**5
            b = 6*(zeta-t)
            det_unit = (t**6-1)//p
            vanishing_unit = -h*(b//p)
            check(chi(det_unit * vanishing_unit, p) == -1)
        print(f"p={p}, contact vector={v}, residue sign={chi(3,p)}")
        check(v == {7: [0,1], 19: [1,1], 43: [1,0]}[p])
    print("pair modulus", 55*prod(p*p for p in contacts))
    # Search the same sufficient condition with no poles or parameter-by-parameter
    # point counts. The list is restricted to the same good residues and bad primes.
    sample = [t for t in range(2, 10001) if t % 5 in (2, 3) and
              min(t % 11, (-t) % 11) in (3, 4, 5) and
              sum(contact(t, p) for p in contacts) >= 2]
    check(sample[:2] == [7, 8])
    print(f"{len(sample)} single parameters among 2..10000, first 12: {sample[:12]}")


if __name__ == '__main__':
    main()
