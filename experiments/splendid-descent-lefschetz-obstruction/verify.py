"""Check affine group algebra identities underlying the descent obstruction."""

import argparse
from itertools import product


class Field:
    """Little-endian coefficient encoding of F_p[t]/(modulus)."""

    def __init__(self, prime, modulus):
        self.prime = prime
        self.modulus = modulus
        self.degree = len(modulus)
        self.order = prime**self.degree
        self.coefficients = [
            tuple((x // prime**i) % prime for i in range(self.degree))
            for x in range(self.order)
        ]
        self.sums = [
            [self.encode([(a + b) % prime for a, b in zip(x, y)])
             for y in self.coefficients]
            for x in self.coefficients
        ]
        self.products = [
            [self.multiply(x, y) for y in self.coefficients]
            for x in self.coefficients
        ]
        self.inverses = {
            x: self.products[x].index(1) for x in range(1, self.order)
        }

    def encode(self, coefficients):
        return sum(a * self.prime**i for i, a in enumerate(coefficients))

    def multiply(self, x, y):
        convolution = [0] * (2 * self.degree - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                convolution[i + j] += a * b
        for i in range(len(convolution) - 1, self.degree - 1, -1):
            for j, coefficient in enumerate(self.modulus):
                convolution[i - self.degree + j] -= convolution[i] * coefficient
        return self.encode([a % self.prime for a in convolution[:self.degree]])

    def power(self, x, exponent):
        value = 1
        for _ in range(exponent):
            value = self.products[value][x]
        return value


class AffineAlgebra:
    """Sparse group algebra on affine maps x -> translation + multiplier*x."""

    def __init__(self, field):
        self.field = field
        self.group = list(product(range(field.order), range(1, field.order)))
        self.one = (0, 1)
        self.zero = {}
        self.neg_one = field.prime - 1
        self.inverse_size = pow(field.order - 1, -1, field.prime)

    def add(self, *terms):
        result = {}
        for term in terms:
            for group_element, coefficient in term.items():
                new = self.field.sums[result.get(group_element, 0)][coefficient]
                if new:
                    result[group_element] = new
                else:
                    result.pop(group_element, None)
        return result

    def scale(self, scalar, term):
        if not scalar:
            return self.zero
        return {g: self.field.products[scalar][a] for g, a in term.items()}

    def multiply(self, left, right):
        field = self.field
        result = {}
        for (v, c), a in left.items():
            for (w, d), b in right.items():
                g = (field.sums[v][field.products[c][w]], field.products[c][d])
                new = field.sums[result.get(g, 0)][field.products[a][b]]
                if new:
                    result[g] = new
                else:
                    result.pop(g, None)
        return result

    def inverse(self, group_element):
        v, c = group_element
        d = self.field.inverses[c]
        return self.field.products[self.neg_one][self.field.products[d][v]], d

    def trace(self, term):
        return term.get(self.one, 0)

    def character(self, exponent, term):
        field = self.field
        result = 0
        for (_, c), coefficient in term.items():
            value = field.products[coefficient][field.power(c, exponent)]
            result = field.sums[result][value]
        return result


def require(condition, label):
    if not condition:
        raise ValueError(label)


def verify(field, control):
    algebra = AffineAlgebra(field)
    add, mul, scale = algebra.add, algebra.multiply, algebra.scale
    q = field.order
    basis = {g: {g: 1} for g in algebra.group}
    norm = {(v, 1): 1 for v in range(q)}
    idempotents = [
        {(0, c): field.products[algebra.inverse_size][field.power(c, (-i) % (q - 1))]
         for c in range(1, q)}
        for i in range(q - 1)
    ]
    require(add(*idempotents) == basis[algebra.one], "Fourier resolution of identity")
    for i, e in enumerate(idempotents):
        n = mul(norm, e)
        if control == "corner" and i == 1:
            n = add(n, e)
        u = add(n, scale(algebra.neg_one, e))
        require(mul(e, n) == n == mul(n, e), "norm lies in the corner")
        require(mul(n, n) == algebra.zero, "norm square in characteristic p")
        require(algebra.trace(mul(u, e)) == 0, "trace dual on identity corner basis")
        require(algebra.trace(mul(u, n)) == 1, "trace dual on norm corner basis")
        inverse = add(scale(algebra.neg_one, e), scale(algebra.inverse_size, n))
        require(mul(u, inverse) == e == mul(inverse, u), "corner unit inverse")
        for j, other in enumerate(idempotents):
            require(mul(e, other) == (e if i == j else algebra.zero), "orthogonality")
            if i != j:
                cross = mul(mul(e, basis[(1, 1)]), other)
                expected = field.products[algebra.inverse_size][algebra.inverse_size]
                require(cross.get((1, 1)) == expected, "nonzero off-diagonal corner")

        orbit_average = scale(algebra.inverse_size, add(n, scale(algebra.neg_one, e)))
        for v in range(q):
            translation = basis[(v, 1)]
            left, right = mul(translation, e), mul(e, translation)
            require(mul(e, left) == (e if v == 0 else orbit_average), "corner basis")
            # Project the two trace coevaluations to the middle norm coordinate.
            recovered_left, recovered_right = [], []
            for g in algebra.group:
                ge = mul(basis[g], e)
                g_inverse = g if control == "coevaluation" else algebra.inverse(g)
                eg_inverse = mul(e, basis[g_inverse])
                c_left = algebra.trace(mul(u, mul(eg_inverse, left)))
                c_right = algebra.trace(mul(u, mul(right, ge)))
                recovered_left.append(scale(c_left, ge))
                recovered_right.append(scale(c_right, eg_inverse))
            require(add(*recovered_left) == mul(left, u), "left trace contraction")
            require(add(*recovered_right) == mul(u, right), "right trace contraction")

        for j in range(q - 1):
            require(algebra.character(j, e) == int(i == j), "Fourier idempotent on simple")
            require(algebra.character(j, n) == 0, "norm on simple")

        orbit = 1
        while i * field.prime**orbit % (q - 1) != i:
            orbit += 1
        for c in range(1, q):
            coefficient = e[(0, c)]
            twisted = field.power(coefficient, field.prime)
            target_index = (i * field.prime) % (q - 1)
            if control == "frobenius" and i == 1:
                target_index = i
            require(twisted == idempotents[target_index][(0, c)], "Frobenius twist")
        if i == 1:
            require(orbit == field.degree, "faithful character field")

    print(f"F_{q}: {q - 1} Fourier corners and trace contractions verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-control", choices=("corner", "coevaluation", "frobenius"))
    arguments = parser.parse_args()
    try:
        # t^2+t+1 and t^3+t+1 over F_2, t^2+1 over F_3.
        for prime, modulus in ((2, (1, 1)), (2, (1, 1, 0)), (3, (1, 0))):
            verify(Field(prime, modulus), arguments.negative_control)
    except ValueError as error:
        parser.exit(1, f"Verification failed: {error}\n")


if __name__ == "__main__":
    main()
