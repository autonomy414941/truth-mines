"""Exact local calculation for the exclusion of two summands of degree four.

The additive group below is C^times written additively. The two coordinates
stand for A,B. Equality is computed modulo the subgroup of short relations.
The finite part uses integer arithmetic in Z[t] with t^2=2 or t^2=t+1.
No root approximations, group tables or third party packages are used.
"""
from itertools import combinations_with_replacement
from math import gcd


def check(condition, data):
    if not condition:
        raise ArithmeticError(data)


O, A, B = (0, 0), (1, 0), (0, 1)


def plusminus(p, q):
    return tuple((p[0]+s*q[0], p[1]+s*q[1]) for s in (1, -1))


def survive(zero):
    """All triples left after three simultaneous compatibility tests."""
    def same(p, q):
        return any(zero(i, j) for i, j in plusminus(p, q))

    letters = []
    for x in (O, A, B, *plusminus(A, B), (2, 0), (0, 2)):
        if not any(same(x, y) for y in letters):
            letters.append(x)

    def letter(x):
        return next((y for y in letters if same(x, y)), None)

    def options(x):
        for fixed, p, q in ((x, A, B), (B, x, A), (A, x, B)):
            y = letter(fixed)
            z, w = map(letter, plusminus(p, q))
            if None not in (z, w):
                yield (tuple(sorted((x, y, z))), tuple(sorted((x, y, w))))

    choices = {x: set(options(x)) for x in letters}
    for step in range(3):
        seen = {x: {t for pair in choices[x] for t in pair} for x in letters}
        choices = {
            x: {pair for pair in choices[x]
                if all(t in seen[y] for t in pair for y in t)}
            for x in letters
        }
    return {t for x in letters for pair in choices[x] for t in pair}


def triple(x, y, z):
    return tuple(sorted((x, y, z)))


def infinite_cases():
    check(not survive(lambda i, j: i == j == 0), "free lattice")
    count = 0
    for a in range(1, 6):
        for b in range(1+min(a, 5-a)):
            count += 1
            actual = survive(lambda i, j: i % a == 0 and j == b*(i//a))
            wanted = set()
            if (a, b) == (1, 0):
                wanted = {triple(B, B, B)}
            if (a, b) == (2, 0):
                c = (1, 1)
                wanted = {triple(B, B, c), triple(c, c, c)}
            check(actual == wanted, (a, b, actual, wanted))
    print("Rank zero and", count, "rank-one relation lattices checked.")


class IntegerPair:
    """a + b*t, t the positive root of t^2 = L*t + K."""
    L, K = 0, 2

    def __init__(self, a, b=0):
        self.a, self.b = a, b

    def __add__(self, other):
        if isinstance(other, int):
            other = IntegerPair(other)
        return IntegerPair(self.a+other.a, self.b+other.b)

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            other = IntegerPair(other)
        return IntegerPair(self.a*other.a+self.K*self.b*other.b,
                           self.a*other.b+self.b*other.a+self.L*self.b*other.b)

    __rmul__ = __mul__

    def nonnegative(self):
        # Twice the number is x + b sqrt(discriminant).
        x, b = 2*self.a+self.L*self.b, self.b
        d = self.L**2+4*self.K
        if b >= 0:
            return x >= 0 or x*x <= d*b*b
        return x >= 0 and x*x >= d*b*b


def evaluate(n, a, b, vertices):
    # The entries are z^i+z^(-i), z=exp(2*pi*i_sqrt_minus_one/n).
    t = IntegerPair(0, 1)
    IntegerPair.L, IntegerPair.K = (1, 1) if n == 5 else (0, 2)
    roots = {
        1: [2], 2: [2, -2], 3: [2, -1], 4: [2, 0, -2],
        5: [2, t+(-1), (-1)*t], 6: [2, 1, -1, -2],
        8: [2, t, 0, (-1)*t, -2],
    }[n]
    v = 1+roots[a]+roots[b]
    f = (2+roots[a])*(2+roots[b])
    x, y, z = [1+roots[i] for i in vertices]
    value = (3*(8+17*v+17*v*v+(-7)*f) + (49+(-52)*f+88*v)*(x+y+z)
             + 33*(x*x+y*y+z*z) + 70*(x*y+y*z+z*x))
    if isinstance(value, int):
        value = IntegerPair(value)
    check(value.nonnegative(), (n, a, b, vertices, value.a, value.b))
    return (value.a, value.b)


def finite_cases():
    count = 0
    rows = 0
    for n in range(1, 26):
        for a, b in combinations_with_replacement(range(n//2+1), 2):
            if gcd(gcd(n, a), b) != 1:
                continue
            count += 1

            def residue(k):
                return min(k % n, (-k) % n)

            def label(v):
                return residue(a*v[0]+b*v[1])

            triples = survive(lambda i, j: (i*a+j*b) % n == 0)
            data = {triple(*map(label, t)) for t in triples}
            if not data:
                continue
            if a == 0 and data <= {(b, b, b)}:
                continue
            if 2*b == n:
                c = residue(a+b)
                if data <= {triple(a, a, c), (c, c, c)}:
                    continue
            rows += 1
            print((n, a, b), [(h, evaluate(n, a, b, h)) for h in sorted(data)])
    check(count == 703 and rows == 6, (count, rows))
    print(count, "cyclic cases checked,", rows, "exceptional rows.")


if __name__ == "__main__":
    infinite_cases()
    finite_cases()
