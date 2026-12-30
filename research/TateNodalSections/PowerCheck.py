"""Finite certificates for mixed powers of the original Dwork sextic.

The only inputs are the equations, primes, parameters and test choices.
All counts, polynomials, local square tests and residue cubics are computed.
"""
from fractions import Fraction as F
from math import isqrt
from MirrorCheck import check, chi, counts, square, split_test
from FullFieldCheck import mul, add, scale, conj, ONE, Z
from CyclicCheck import Sums, LABELS, UNIT


def charpoly_data(model, ext, t):
    p = model.p
    check(model.q == p and ext.q == p*p and t % p and (t**6-1) % p)
    fields = {}
    for name in LABELS:
        T, delta = model.trace(name, t), model.det(name, t)
        check(mul(delta, conj(delta)) == ONE)
        if name in ("U", "W"):
            fields[name] = (T, delta)
            e2 = delta if name == "W" else mul(delta, conj(T))
            expected = add(mul(T, T), scale(e2, -2))
            check(ext.trace(name, t) in (expected, conj(expected)), p, t, name)
            continue
        check(T[1] == delta[1] == 0 and abs(delta[0]) == 1)
        T, delta = T[0], int(delta[0])
        T2 = ext.trace(name, t)[0]
        if name in "ABC":
            y = T - delta
            check(T2 == y*y-1, p, t, name)
            fields[name] = delta, y
        elif name in "DH" and delta < 0:
            check(T2 == T*T)
            fields[name] = delta, T
        else:
            a = T - delta if name == "V" else T
            b = (T*T-T2)/2 - 2 - (delta*a if name == "V" else 0)
            fields[name] = delta, a, b
    T, delta = fields["W"]
    check(mul(T, conj(T))[0]-2 == fields["A"][0]*fields["A"][1])
    check(any(x.denominator != 1 for x in delta), "integral plane determinant")
    return fields


def matched_rank_four(model, t, name):
    # Separate check with four-factor root sums. No sextic product
    # distributions enter the calculation of this predicted trace.
    b = tuple(int(i) for i in LABELS[name] if i != "0")
    R = (0,)*(5-len(b)) + b[1:]
    M = [i for i in range(6) if i not in R]
    check(len(M) == len(R) == 4)
    q, n = model.q, model.n
    factor = scale(model.projective(b), F(q)**(2-len(b)))
    conv = ONE
    for a, c in zip(R, M):
        if a:
            factor = mul(factor, model.projective((c, -a % 6, (a-c) % 6)))
            factor = scale(factor, (-1)**(c*(n//2)))
        tab = [Z]*n
        for i, j in model.ratios:
            if j >= 0:
                tab[i] = UNIT[(a*i+(c-a)*j) % 6]
        conv = model.modpair(mul(conv, model.pack(tab)))
    tr = model.extract(conv, (-6*model.log[t % model.p]) % n)
    return scale(mul(factor, tr), F(1, q*q))


def is_prime(l):
    return l >= 2 and all(l % i != 0 for i in range(2, isqrt(l)+1))


def cubic_roots(data, l):
    check(l % 6 == 1 and is_prime(l), l)
    T, d = data
    check(d in UNIT and any(x.denominator != 1 for x in T))
    zeta = [a for a in range(l) if (a*a-a+1) % l == 0]
    check(len(zeta) == 2)
    out = []
    for r in zeta:
        def residue(v):
            return (v.numerator*pow(v.denominator, -1, l)) % l
        def red(pair):
            return (residue(pair[0])+r*residue(pair[1])) % l
        a, b, c = red(T), red(mul(d, conj(T))), red(d)
        out.append([x for x in range(l) if ((x-a)*x*x+b*x-c) % l == 0])
    check(sorted(pow(x, -1, l) for x in out[0]) == out[1])
    return out[0]


def discr(data):
    d, a, b = data
    return a*a-4*b, (4+b)**2-4*a*a


def quadratic_field(y):
    # Rational trace y not integral proves nontorsion.
    check(abs(y) < 2 and y.denominator != 1, y)
    d = 4-y*y
    n = d.numerator*d.denominator
    i = 2
    while i*i <= n:
        while n % (i*i) == 0:
            n //= i*i
        i += 1
    check(square(F(d, n)))
    return -n


def pair_fields(row):
    if len(row) == 2:
        return (quadratic_field(row[1]),)
    delta, a, b = row
    D, P = discr(row)
    check(delta == 1 and D > 0 and P > 0 and square(P))
    u = F(isqrt(P.numerator), isqrt(P.denominator))
    return tuple(quadratic_field((b+sign*u)/2) for sign in (-1, 1))


def show(x):
    if isinstance(x, tuple):
        return "("+",".join(map(show, x))+")"
    return str(x)


def finite_certificate(p, t, s, l):
    check(split_test(*s["V"][1:]) == "pass")
    D, P = discr(s["V"])
    check(not square(D) and not square(P) and not square(D*P))
    check(any(x.denominator != 1 for x in s["V"][1:]))
    check(not cubic_roots(s["U"], l))
    fields = [-3]
    for name in "ABCDH":
        fields.extend(pair_fields(s[name]))
    check(len(set(fields)) == len(fields))
    print("full powers", p, t, "quadratic fields", fields,
          "dihedral quartic and irreducible cubic mod", l)
    print("  V, A, B, C, D, H, U, W", show(tuple(s[v] for v in LABELS)))


def valuation(x, p):
    def step(n):
        check(n != 0)
        v = 0
        while n % p == 0:
            v, n = v+1, n//p
        return v
    return step(x.numerator)-step(x.denominator)


def square_sign(x, l):
    check(valuation(x, l) == 0)
    return chi(x.numerator*x.denominator, l)


def ratio_signs(upper, lower, name, l):
    signs = []
    for row in (upper[name], lower[name]):
        fields = pair_fields(row)
        check(len(set(fields)) == len(fields))
        sig = [square_sign(F(x), l) for x in fields]
        signs.append(tuple(sorted(sig)))
    check(signs[0] != signs[1], name, l)
    return tuple(signs)


def number_certificate(cases):
    tr5 = counts(5, 1, [2])[2][1]
    tr25 = Sums(5, 2).trace("V", 2)[0]
    a = tr5+1
    b = (tr5**2-tr25)/2+a-2
    check(split_test(a, b) == "pass")
    d5, p5 = discr((-1, a, b))
    d97, p97 = discr(cases[97, 13]["V"])
    check([square_sign(x, 23) for x in (d5, p5, p97)] == [-1, -1, 1])
    _, p31 = discr(cases[31, 13]["V"])
    check(valuation(p31, 7) == 1 and valuation(p97, 7) == 0)
    print("rank five", "D5 P5 P97 P31", show((d5, p5, p97, p31)),
          "opposite local squareclasses at 23 and 7")
    for t, l, cubic_prime in ((13, 181, 13), (17, 1009, 19)):
        high, low, mid = (cases[p, t] for p in (97, 31, 37))
        check(t % 5 in (2, 3) and high == cases[97, 13])
        check(l % 6 == 1 and is_prime(l))
        check(not cubic_roots(high["U"], l) and not cubic_roots(low["U"], cubic_prime))
        r = cubic_roots(low["U"], l)
        check(len(r) == 3)
        print("number field t", t, "auxiliary", l,
              "U irreducible at 97, splits at 31", r)
        for v in "ABCDH":
            test = low if v in "ABC" else mid
            signs = ratio_signs(high, test, v, l)
            print(" ", v, show(test[v]), pair_fields(test[v]), "signs", show(signs))
        for q in ((7,) if t == 13 else (7, 307)):
            check(is_prime(q) and valuation(F(t**6-1), q) == 1 and chi(3, q) == -1)
    check(valuation(F(13**6-1), 61) == 1 and (17**6-1) % 61 != 0)
    check(valuation(F(17**6-1), 307) == 1 and (13**6-1) % 307 != 0)
    print("simple contacts and separation verified")


def main():
    cases = {}
    for p, ts in ((31, (2, 13, 17)), (37, (13, 17)), (97, (13, 17))):
        base, ext = Sums(p, 1), Sums(p, 2)
        for t in ts:
            cases[p, t] = charpoly_data(base, ext, t)
            for model in (base, ext):
                for name in ("D", "H"):
                    expected = matched_rank_four(model, t, name)
                    check(expected == model.trace(name, t), model.q, t, name, expected)
        print("weighted traces and degree-two consistency", p, list(ts))
    finite_certificate(31, 2, cases[31, 2], 13)
    finite_certificate(97, 13, cases[97, 13], 19)
    number_certificate(cases)


if __name__ == "__main__":
    main()
