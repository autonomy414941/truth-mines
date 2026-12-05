"""Check the sharp cutoffs and explicit obstructions on both sides of them."""
from itertools import combinations
from collections import Counter
from math import factorial, prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Field:
    """F_p[T] modulo a monic polynomial, in base-p coefficient encoding."""

    def __init__(self, p, modulus):
        self.p = p
        self.size = p**(len(modulus)-1)
        degree = len(modulus)-1
        digits = [[(x//(p**j)) % p for j in range(degree)] for x in range(self.size)]

        def encode(vector):
            return sum((a % p)*(p**j) for j, a in enumerate(vector[:degree]))

        def multiply(a, b):
            vector = [0]*(2*degree-1)
            for i, u in enumerate(a):
                for j, v in enumerate(b):
                    vector[i+j] += u*v
            for h in range(len(vector)-1, degree-1, -1):
                for i in range(degree):
                    vector[h-degree+i] -= vector[h]*modulus[i]
            return encode(vector)

        self.add = [[encode([x+y for x, y in zip(a, b)]) for b in digits] for a in digits]
        self.mul = [[multiply(a, b) for b in digits] for a in digits]
        self.neg = [row.index(0) for row in self.add]
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]

    def product(self, values):
        out = 1
        for x in values:
            out = self.mul[out][x]
        return out

    def total(self, values):
        out = 0
        for x in values:
            out = self.add[out][x]
        return out

    def delta(self, seq):
        return self.product(self.add[y][self.neg[x]] for x, y in combinations(seq, 2))


def pairings(field, nodes, b, e, vector):
    # Raw determinants on the moment curve; u comes first in each Vandermonde.
    for s in combinations(nodes, b-1):
        for u in combinations([x for x in nodes if x not in s], e):
            terms = []
            for i in nodes:
                if i in s or i in u:
                    continue
                c = tuple(sorted(s+(i,)))
                terms.append(field.product([vector[c]] + [field.delta((x,)+c) for x in u]))
            yield field.total(terms)


def check_frobenius():
    # T^3-T-1 has no root in F_3. Nodes 0,...,7 select eight grid points.
    for modulus, nodes, zero_count in [([1, 0, 1], tuple(range(1, 9)), 10),
                                       ([2, 2, 0, 1], tuple(range(8)), 0)]:
        field = Field(3, modulus)
        vector = {}
        for c in combinations(nodes, 4):
            d = [t for t in nodes if t not in c]
            e2 = field.total(field.mul[x][y] for x, y in combinations(d, 2))
            vector[c] = field.mul[e2][field.inv[field.delta(c)]]
        require(sum(x == 0 for x in vector.values()) == zero_count, "kernel support")
        checks = list(pairings(field, nodes, 4, 1, vector))
        require(len(checks) == 280 and not any(checks), "raw column pairing")
        row = next(iter(vector))
        vector[row] = field.add[vector[row]][1]
        require(any(pairings(field, nodes, 4, 1, vector)), "corruption survived")


def check_interpolation():
    field = Field(11, [0, 1])
    for b, e in [(1, 1), (2, 0), (2, 1), (3, 2)]:
        for delta in (-1, 0, 1):
            nodes = tuple(range(2*b+e+delta))
            deriv = {i: prod(i-j for j in nodes if i != j) % 11 for i in nodes}
            # Undo the row scaling Delta(C)^e to test the original matrix.
            vector = {c: field.mul[field.product([field.delta(c)]*2)]
                                  [field.inv[field.product([deriv[i] for i in c]
                                                           + [field.delta(c)]*e)]]
                      for c in combinations(nodes, b)}
            require(all(vector.values()), "zero barycentric weight")
            require(any(pairings(field, nodes, b, e, vector)) == (delta == -1),
                    "wrong interpolation endpoint")


def check_seven_point_inverse():
    nodes = range(7)
    rows = tuple(map(frozenset, combinations(nodes, 4)))
    for target in rows:
        for c in rows:
            total = sum((-3, 1, -1, 3)[len(target.intersection(s))]
                        for s in combinations(c, 3))
            require(total == 12*int(target == c), "seven-point inclusion identity")


def check_symbolic_frobenius(p, e, s):
    # Restrict the algebra to a set of |D|+1 variables. Keep theta formal.
    d = (e+1)*(p-1) + s
    base = e+2
    node_powers = [base**i for i in range(d+1)]

    def multiply_linear(terms, j):
        expanded = Counter()
        for (mask, degree), coeff in terms.items():
            for i, exponent in enumerate(node_powers):
                bit = 1 << i
                if not mask & bit:
                    expanded[mask | bit, degree+j*exponent] += coeff
        return {key: value % p for key, value in expanded.items() if value % p}

    terms = {(sum(1 << i for i in subset), (e+1)*sum(node_powers[i] for i in subset)): 1
             for subset in combinations(range(d+1), s)}
    for j in range(e+1):
        for _ in range(p-1):
            terms = multiply_linear(terms, j)
    for j in range(e+1):
        require(not multiply_linear(terms, j), "Q escapes a linear annihilator")
    expected = factorial(d) // (factorial(s)*factorial(p-1)**(e+1))
    counts = Counter(mask for mask, degree in terms)
    require(len(counts) == d+1 and set(counts.values()) == {expected}, "support of Q")
    require(set(terms.values()) == {factorial(p-1)**(e+1) % p}, "coefficient of Q")


def main():
    check_seven_point_inverse()
    check_interpolation()
    check_frobenius()
    for params in [(3, 0, 0), (5, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 1)]:
        check_symbolic_frobenius(*params)
    print("1225 integer inverse identities; 12 interpolation boundary cases; "
          "560 exact raw pairings over F_9/F_27; both corruptions detected; five symbolic Frobenius products.")


if __name__ == "__main__":
    main()
