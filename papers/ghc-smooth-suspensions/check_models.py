"""Finite exact checks for the suspension and cubic realization formulas.

Run under CPython without third-party packages. The gate representation
is sparse and the coordinate changes work over any given prime field.
"""

from collections import Counter
from itertools import product
from random import Random


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def reciprocal():
    count = 0
    # P = z^h - x, g = x^h * (x+1)^i. Characteristics do not divide h.
    for p in (5, 7, 11, 17):
        for h in range(1, 5):
            for i in range(4):
                for x in range(p):
                    g = pow(x, h, p)*pow(1+x, i, p) % p
                    lhs = {z for z in range(p) if g and (z**h-x) % p == 0}
                    rhs = {t for t in range(p) if (1-x*(g*t)**h) % p == 0}
                    check({pow(g*z, -1, p) for z in lhs} == rhs, p, h, x, g)
                    check({pow(g*t, -1, p) for t in rhs} == lhs, p, h, x, g)
                    for t, q in product(range(p), repeat=2):
                        old_t = (q*t) % p
                        new_g = (g*q) % p
                        check(x*(pow(new_g*t, h, p)-pow(g*old_t, h, p)) % p == 0)
                        count += 1
    return count


class Gates:
    """The expression 1 - x * (x^h * t)^h with at most two uses per wire."""

    def __init__(self, h, padding):
        self.ops = []
        self.colors = [0, 0]  # x,t
        x, t = 0, 1
        g = x
        for _ in range(h-1):
            x = self.gate(0, "copy", x)
            g = self.gate(0, "mul", g, self.gate(1, "copy", x))
        gt = self.gate(0, "mul", g, self.gate(1, "copy", t))
        acc = x
        for _ in range(h):
            new_gt = self.gate(1, "copy", gt)
            acc = self.gate(0, "mul", acc, new_gt)
            gt = new_gt
        acc = self.gate(0, "mul", acc, self.gate(1, "minus"))
        self.gate(0, "add", acc, self.gate(0, "one"))
        for _ in range(padding):
            self.gate(0, "copy", len(self.colors)-1)
        self.h = h

    def gate(self, color, op, *args):
        self.ops.append((op, args))
        self.colors.append(color)
        return len(self.colors)-1

    def monomials(self):
        terms = [((len(self.colors)-1,), 1)]
        for j, (op, args) in enumerate(self.ops):
            z = len(self.colors) + j
            terms.append(((j+2, z), 1))
            if op in ("copy", "add"):
                terms.extend(((t, z), -1) for t in args)
            elif op == "mul":
                terms.append(((*args, z), -1))
            else:
                terms.append(((z,), 1 if op == "minus" else -1))
        return terms

    def inspect(self):
        colors = self.colors + [2]*len(self.ops)
        terms = self.monomials()
        check(len(self.ops) >= 1)
        check(max(len(t) for t, _ in terms) == 3)
        check(len({tuple(sorted(t)) for t, _ in terms}) == len(terms))
        occurrences = Counter()
        for term, coeff in terms:
            check(len({colors[i] for i in term}) == len(term))
            check(abs(coeff) == 1)
            occurrences.update(term)
        check(max(occurrences.values()) <= 3, self.h, occurrences)
        return len(terms)

    def step(self, j, vec):
        op, args = self.ops[j]
        aa = [vec[i] for i in args]
        if op == "mul":
            return aa[0]*aa[1]
        if op in ("add", "copy"):
            return sum(aa)
        return 1 if op == "one" else -1

    def values(self, w, errors, p):
        vec = list(w)
        for j, err in enumerate(errors):
            vec.append((err+self.step(j, vec)) % p)
        return vec

    def translate(self, w, u, p):
        # Keep each variable as a constant plus a sum of u_i Q_i.
        # For multiplication use AB - ab = (A-a)B + a(B-b).
        a = len(self.ops)
        base = self.values(w, [0]*a, p)
        active = self.values(w, u, p)
        x, t = w
        check(base[-1] == (1-x*(x**self.h*t)**self.h) % p)
        coeffs = [[0]*a for _ in w]
        for j, (op, args) in enumerate(self.ops):
            if op == "mul":
                t, s = args
                row = [(r*active[s]+base[t]*z) % p
                       for r, z in zip(coeffs[t], coeffs[s])]
            else:
                row = [sum(coeffs[i][k] for i in args) % p for k in range(a)]
            row[j] += 1
            check((active[j+2]-base[j+2]-sum(r*v for r, v in zip(row, u))) % p == 0)
            coeffs.append(row)
        return coeffs[-1]

    def run(self, p, rng):
        a = len(self.ops)
        vec = [rng.randrange(p) for _ in self.colors]
        w = vec[:2]
        z = [rng.randrange(p) for _ in self.ops]
        u = [(vec[j+2]-self.step(j, vec)) % p for j in range(a)]
        shift = self.translate(w, u, p)
        v = [(s+t) % p for s, t in zip(z, shift)]
        check(self.values(w, u, p) == vec)
        check([(t-s) % p for s, t in zip(shift, v)] == z)
        all_vars = vec+z
        value = 0
        for term, coeff in self.monomials():
            for i in term:
                coeff *= all_vars[i]
            value += coeff
        x, t = w
        expected = 1-x*(x**self.h*t)**self.h + sum(s*t for s, t in zip(u, v))
        check((value-expected) % p == 0)


def cubics():
    rng = Random(1969)
    total = count = 0
    for h, pad in product(range(1, 9), range(4)):
        gates = Gates(h, pad)
        total += gates.inspect()
        for p in (2, 3, 5, 11, 29, 97):
            for _ in range(12):
                gates.run(p, rng)
                count += 1
    return total, count


def indices():
    count = 0
    for m, r, a in product(range(20), range(10), range(10)):
        k = m+r
        j = k+2*a
        if j == 0:
            continue
        check(j+r-2*(a+r) == m)
        check(1+k+2*a == j+1)
        if r:
            check(k-1+(r-1)+2*a+2 == j+r)
            check((k-1)+2*a == j-1)
        else:
            check(k == m)
        if k == 0:
            check(j == 2*a and a > 0)
        count += 1
    return count


if __name__ == "__main__":
    print("reciprocal substitutions", reciprocal())
    print("monomial incidences and coordinate trials", cubics())
    print("indices", indices())
