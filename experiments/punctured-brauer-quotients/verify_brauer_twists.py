"""Finite tests for marked Brauer quotients, local transport and Morita parameters."""

from itertools import combinations, product
from math import gcd


def require(condition, message):
    if not condition:
        raise ValueError(message)


def subspaces(vectors, add, prime, zero):
    """List additive subgroups by adjoining one vector at a time."""
    trivial = frozenset([zero])
    spaces = {trivial}
    pending = [trivial]
    while pending:
        space = pending.pop()
        for v in vectors:
            if v in space:
                continue
            enlarged = set(space)
            term = zero
            for _ in range(1, prime):
                term = add(term, v)
                enlarged.update(add(term, w) for w in space)
            candidate = frozenset(enlarged)
            if candidate not in spaces:
                spaces.add(candidate)
                pending.append(candidate)
    return spaces


class Field:
    """Small prime fields and polynomial-basis binary fields."""

    def __init__(self, size, generator):
        self.size = size
        self.modulus = {4: 0b111, 16: 0b10011}.get(size)
        self.prime = 2 if self.modulus else size
        self.powers = [1]
        for _ in range(1, size - 1):
            self.powers.append(self.mul(self.powers[-1], generator))
        require(set(self.powers) == set(range(1, size)), "generator misses a unit")

    def add(self, x, y):
        return x ^ y if self.modulus else (x + y) % self.prime

    def mul(self, x, y):
        if not self.modulus:
            return x * y % self.prime
        result = 0
        while y:
            if y & 1:
                result ^= x
            x <<= 1
            if x & self.size:
                x ^= self.modulus
            y >>= 1
        return result


def brauer_quotients(field):
    m = field.size - 1
    vectors = list(product(range(field.size), repeat=2))
    group = list(product(range(m), repeat=2))

    def add(x, y):
        return tuple(field.add(s, t) for s, t in zip(x, y))

    spaces = subspaces(vectors, add, field.prime, (0, 0))
    nontrivial = [q for q in spaces if len(q) > 1]
    stabilizers = {}
    for q in nontrivial:
        fixed = set()
        for h in group:
            scalars = [field.powers[i] for i in h]
            if all(all(field.mul(s, x) == x for s, x in zip(scalars, v)) for v in q):
                fixed.add(h)
        stabilizers[q] = fixed
        require(all(h[1] * t[0] % m == 0 for h in fixed for t in fixed),
                "surviving local cocycle is nontrivial")
    for q, h in stabilizers.items():
        for t, j in stabilizers.items():
            if q <= t:
                require(h & j == j, "iterated Brauer projection misses a component")

    axes = {(x, 0) for x in range(field.size)}
    axis = stabilizers[frozenset(axes)]
    require((0, 1) in axis and (1, 0) not in axis, "axis transporter control")
    phases = set()
    for a in range(m):
        g, h = (1, 0), (0, 1)
        forward = a * g[1] * h[0]
        reverse = a * h[1] * g[0]
        phases.add((forward - reverse) % m)
    require(len(phases) == m, "markings collapse when transport is included")
    require(any(h[1] * t[0] % m for h in group for t in group),
            "omitting the trivial subgroup must matter for the local cocycles")
    return len(nontrivial)


def inflation_kernels():
    """Test all alternating twists on E = (C2)^3 at every subspace H."""
    space = range(8)
    subgroups = subspaces(space, int.__xor__, 2, 0)
    pairs = list(combinations(range(3), 2))

    def twist(mask, g, h):
        return sum(((mask >> r) & (g >> i) & (h >> j) & 1)
                   for r, (i, j) in enumerate(pairs)) % 2

    for subgroup in subgroups:
        ordinary = set()
        transported = set()
        for mask in range(8):
            def commutes(g, h):
                return twist(mask, g, h) == twist(mask, h, g)

            if all(commutes(g, h) for g in subgroup for h in subgroup):
                ordinary.add(mask)
            if all(commutes(g, h) for g in space for h in subgroup):
                transported.add(mask)
        dimension = len(subgroup).bit_length() - 1
        codimension = 3 - dimension
        require(len(transported) == 2 ** (codimension * (codimension - 1) // 2),
                "wrong inflated kernel size")
        if dimension == 1:
            require(len(ordinary) == 8 and len(transported) == 2,
                    "restriction alone or universal detection gives a wrong kernel")

    # The order-sixteen dihedral cover of the order-eight dihedral group.
    # Every lift of the central half-turn is conjugated to its negative lift.
    def multiply(u, v):
        i, j = u
        r, s = v
        return ((i + (-1) ** j * r) % 8, (j + s) % 2)

    for lift in ((2, 0), (6, 0)):
        reflection = (0, 1)
        conjugate = multiply(multiply(reflection, lift), reflection)
        require(conjugate == multiply((4, 0), lift) and conjugate != lift,
                "nonabelian conjugation control lost the central involution")


def torus_exponents(p, d, a):
    """Compute the commutation matrix from multiplication of weighted lifts."""
    m = p ** d - 1
    inverse = pow(a, -1, m)
    generators = []
    for i in range(d):
        weight = p ** i
        generators.append(((weight, 0), (0, inverse * weight % m)))
    for i in range(d):
        weight = p ** i
        generators.append(((0, weight), (-inverse * weight % m, 0)))

    def phase(left, right):
        _, (i, j) = left
        (x, y), (r, _) = right
        return (i * x + j * y + a * j * r) % m

    matrix = [[(phase(left, right) - phase(right, left)) % m
               for right in generators] for left in generators]
    for i in range(d):
        for j in range(d):
            require(matrix[i][d + j] == inverse * p ** (i + j) % m,
                    "wrong commutation sign or scalar")
            require(matrix[i][j] == matrix[d + i][d + j] == 0, "axis not commutative")
    return matrix


def degree_two_product(field, matrix, v, w):
    """Multiply linear forms in the ordered monomial basis, modulo truncation."""
    coefficients = []
    for i, x in enumerate(v):
        if field.prime > 2:
            coefficients.append(field.mul(x, w[i]))
        for j in range(i + 1, len(v)):
            forward = field.mul(x, w[j])
            backward = field.mul(field.mul(v[j], w[i]), field.powers[matrix[j][i]])
            coefficients.append(field.add(forward, backward))
    return tuple(coefficients)


def scalar_spectrum(field, d, a):
    m = field.size - 1
    matrix = torus_exponents(field.prime, d, a)
    vectors = [v for v in product(range(field.size), repeat=2*d) if any(v)]
    if field.prime == 2:
        mixed = (1,) + (0,) * (d - 1) + (1,) + (0,) * (d - 1)
        require(any(degree_two_product(field, matrix, mixed, mixed)),
                "mixed linear form should fail square-zero")
        vectors = [v for v in vectors if not any(degree_two_product(field, matrix, v, v))]
        require(len(vectors) == 2 * (field.size ** d - 1), "wrong square-zero locus")
    # Odd characteristic: dropping the nilpotence constraint gives an upper bound;
    # all listed values must already be attained by pairs of coordinate vectors.
    observed = set()
    for v in vectors:
        for w in vectors:
            forward = degree_two_product(field, matrix, v, w)
            if not any(forward):
                continue
            reverse = degree_two_product(field, matrix, w, v)
            pivot = next(i for i, value in enumerate(forward) if value)
            for exponent in range(1, m):
                scalar = field.powers[exponent]
                if field.mul(scalar, reverse[pivot]) == forward[pivot] and all(
                    field.mul(scalar, y) == x for x, y in zip(forward, reverse)
                ):
                    observed.add(exponent)
    inverse = pow(a, -1, m)
    expected = {sign * inverse * field.prime ** i % m for sign in (-1, 1) for i in range(d)}
    require(observed == expected, "linear-form spectrum disagrees with the generators")
    return frozenset(observed)


def square_zero_control():
    """Compare F4 parameters over F16, where extra commutation scalars exist."""
    field = Field(16, 2)
    # A cube root in F16 is the fifth power of a primitive element.
    matrix = [[5 * exponent for exponent in row] for row in torus_exponents(2, 2, 1)]
    v = (1, 0, 1, 0)
    require(any(degree_two_product(field, matrix, v, v)), "expected a nonzero square")
    spurious = set()
    for t in range(16):
        w = (1, 0, t, 0)
        forward = degree_two_product(field, matrix, v, w)
        reverse = degree_two_product(field, matrix, w, v)
        if any(forward):
            for exponent, scalar in enumerate(field.powers):
                if all(x == field.mul(scalar, y) for x, y in zip(forward, reverse)):
                    spurious.add(exponent)
    require(spurious - {0, 5, 10}, "dropping the square-zero hypothesis should add scalars")


def parameter_orbits():
    cases = [(2, 3), (2, 5), (3, 3), (3, 4), (5, 2), (7, 2)]
    counts = []
    for p, d in cases:
        m = p ** d - 1
        units = {a for a in range(m) if gcd(a, m) == 1}
        classes = {}
        for a in units:
            matrix = torus_exponents(p, d, a)
            spectrum = frozenset(x for row in matrix for x in row if x)
            classes.setdefault(spectrum, set()).add(a)
        for parameters in classes.values():
            a = min(parameters)
            require(parameters == {sign * a * p ** i % m
                                   for sign in (-1, 1) for i in range(d)},
                    "matrix spectrum misclassified Morita parameters")
        counts.append(len(classes))
    require(counts == [1, 3, 2, 4, 2, 4], "unexpected orbit count")
    return counts


def main():
    local = [brauer_quotients(field) for field in (Field(4, 2), Field(5, 2))]
    require(local == [66, 7], "incomplete subspace enumeration")
    inflation_kernels()
    square_zero_control()
    scalar_spectrum(Field(4, 2), 2, 1)
    field = Field(11, 2)
    first, second, third = [scalar_spectrum(field, 1, a) for a in (1, 3, 9)]
    require(first != second and first == third, "unequal/equivalent parameter controls")
    print(f"PASS: {sum(local)} nontrivial subgroups, all rank-three binary inflation kernels, "
          "dihedral transport, and exhaustive linear-form spectra in F4 and F11.")
    print(f"PASS: Morita orbit counts {parameter_orbits()} with crossed-product sign checks.")


if __name__ == "__main__":
    main()
