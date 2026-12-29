"""Finite calculations in Quadratic pencils. Run with Python 3 and SymPy."""

from itertools import permutations, product
from math import gcd, lcm

from sympy import Symbol, cos, discriminant, pi, simplify, sqrt


def require(ok, *data):
    if not ok:
        raise ValueError(data)


MODELS = {
    (6, 8): ("A", "ut"), (4, 8): ("A", "ut"), (3, 8): ("A", "t"),
    (6, 12): ("B", "ut"), (4, 12): ("C", "t"),
    (6, 10): ("D0", "ut"), (3, 5): ("D1", "u"),
    (4, 5): ("D2", "u"), (4, 10): ("D2", "t"),
}
OTHER = {5: 2, 8: 3, 10: 3, 12: 5}


def fractions(k, n, m, sign, N):
    require(N % n == N % k == 0 and gcd(m, n) == 1)
    r, v = m * (N // n), sign * (N // k)
    return tuple(i % N for i in (r - v, v, v, -r - v))


def units(N):
    return tuple(g for g in range(1, N) if gcd(g, N) == 1)


def conjugate(a, g, N):
    return tuple(g * i % N for i in a)


def matched(x, y, e, f, N):
    return (tuple((x[i] + y[j]) % N for i, j in zip(e, f))
            + tuple(x[i] for i in range(4) if i not in e)
            + tuple(y[i] for i in range(4) if i not in f))


def test_pair(first, second, sign, e, f, positive):
    k, n = first
    l, r = second
    N = lcm(k, n, l, r)
    a = fractions(k, n, 1, sign, N)
    b = fractions(l, r, OTHER[r], 1, N)
    seen = set()
    for g in units(N):
        x = conjugate(a, g, N)
        y = conjugate(b, g, N)
        active = (g % n in (1, n - 1))
        require(active == (g % r in (1, r - 1)), g, n, r)
        require(all(x) and all(y), g, x, y)
        anti = positive(g)
        seen.add((active, anti))
        pure = (1 if anti else 3) * N
        require((sum(x), sum(y)) == ((2*N, pure) if active else (pure, 2*N)),
                g, x, y, anti)
        z = matched(x, y, e, f, N)
        count = sum(bool(i) for i in z)
        require(sum(z) == (N if anti else (count-1)*N), g, z)
        if anti:
            require(all(x[i]+y[j] >= N for i, j in zip(e, f)), g, x, y)
    require(len(seen) == 4, seen)
    return len(units(N))


def branches():
    count = 0
    for k, n in MODELS:
        count += test_pair((k, n), (k, n), -1, (1, 2), (1, 2),
                           lambda g: (g % n in (1, n-1)) == (g % k == 1))
    count += test_pair((6, 12), (4, 12), 1, (0, 3), (1, 2), lambda g: g % 3 == 1)
    count += test_pair((6, 10), (3, 5), 1, (0, 3), (0, 3), lambda g: g % 3 == 1)
    print(f"9 self and 2 mixed pencils, {count} simultaneous unit checks")
    # Fixed positive primitive deck labels, rotation 1 and 2, deck elliptic.
    for k in (3, 4):
        N = lcm(k, 5)
        a = fractions(k, 5, 1, 1, N)
        b = fractions(k, 5, 2, 1, N)
        tests = [(conjugate(a, g, N), conjugate(b, g, N))
                 for g in units(N) if g % k == 1]
        choices = list(product(permutations(range(4), 2), repeat=2))
        good = [(e, f) for e, f in choices
                if all(sum(matched(x, y, e, f, N)) == N for x, y in tests)]
        require(len(choices) == 144 and not good, k, good)
        print(f"({k},5) positive pair, rotation (1,2): 0/144 work")


def eq(a, b):
    require(simplify(a - b) == 0, a, b)


def symbols():
    # Entries (d, A', B', u, v, flip) encode A=u^2 A', B=v^2 B'
    # or -AB=v^2 B' for flip=True.
    r, s, t = sqrt(2), sqrt(3), sqrt(5)
    h = (1+t)/2
    tab = {
        (6, 8): (2, r, -2-r, 1, 1, False),
        (4, 8): (2, 2+2*r, -2*(2+r), 1, 1, False),
        (3, 8): (2, 4+3*r, -3*(2+r), 1, 1, False),
        (6, 12): (3, 1+s, -2-s, 1, 1, False),
        (4, 12): (3, 3+2*s, -2*(2+s), 1, 1, False),
        (6, 10): (5, t, h, 1, t, True),
        (3, 5): (5, h, -3, h, h, False),
        (4, 5): (5, h, -2, 1, h, False),
        (4, 10): (5, t, 2*h, h, h*t, True),
    }
    require(tab.keys() == MODELS.keys())
    for (k, n), (d, a, b, u, v, flip) in tab.items():
        x = 2+2*cos(2*pi/n)
        w = 2*cos(2*pi/k)
        A, B = x*(x-2-w), x*(w-2)
        eq(A, u*u*a)
        eq(-A*B if flip else B, v*v*b)
        require(simplify(2-w) > 0 and simplify(x-2-w) > 0)
        for z in (a, b):
            conjug = z.subs(sqrt(d), -sqrt(d)) if hasattr(z, 'subs') else z
            norm = simplify(z*conjug)
            require(norm.is_Integer and norm != 0 and simplify(conjug) < 0, z)
            rest = abs(int(norm))
            for p in (2, 3, 5):
                while rest % p == 0:
                    rest //= p
            require(rest == 1, norm)
    # Units at all possibly ramified odd primes. An element of F_9
    # is a nonzero square iff its norm in F_3 is one.
    require((4**2-2*3**2) % 3 == 1, "A inert 3")
    require((-2*2) % 3 == 2 and 3**2-3*2**2 == -3, "C ramified 3")
    require(pow(2, -1, 5) == 3 and {i*i % 5 for i in range(5)} == {0, 1, 4})
    require((1-5)//4 % 3 == 2, "D1 inert 3")
    print("9 quaternion symbols, real signs and odd residues")


def models():
    x, b = Symbol("x"), Symbol("b")
    rows = {6: (0, -3, b+2), 4: (8, -4*b, 0), 3: (9, -6*b, b*b)}
    count = 0
    for k, (a2, a4, a6) in rows.items():
        j = {6: 1, 4: 2, 3: 3}[k]
        delta = discriminant(x**3 + a2*x**2 + a4*x + a6, x)
        unit = simplify(delta / (b**j*(b+4)))
        require(unit.is_Rational and unit != 0, k, unit)
        for root in (0, -4):
            require(simplify(a2**2-3*a4).subs(b, root) != 0)
        for (deck, n), (_, ts) in MODELS.items():
            if k != deck:
                continue
            for tag in ts:
                t = int(tag == "t")
                require(not t or n % 2 == 0)
                e = n // (1+t)
                for i, a in enumerate((a2, a4, a6), 1):
                    if a != 0:
                        degree = 0 if isinstance(a, int) else a.as_poly(b).degree()
                        require(e*degree+t*i <= 4*i, k, n, tag, i)
                require(0 <= 24-6*t-(j+1)*e < 12, k, n, tag)
                count += 1
    require(count == 13)
    print("13 minimal-model degree checks")


if __name__ == "__main__":
    branches()
    symbols()
    models()
