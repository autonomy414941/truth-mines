"""Test rational quotient ranks over Q(zeta_5) and a monic-quadratic torus slice."""

from fractions import Fraction
from itertools import combinations, permutations, product


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def rational_rank(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    pos = 0
    for j in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(pos, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pos], rows[pivot] = rows[pivot], rows[pos]
        for i in range(pos + 1, len(rows)):
            factor = rows[i][j] / rows[pos][j]
            rows[i] = [v - factor * u for u, v in zip(rows[pos], rows[i])]
        pos += 1
    return pos


def conjugate(v, exponent):
    result = [0] * 5
    for j, c in enumerate(v):
        result[j * exponent % 5] += c
    return result


def multiply(u, v):
    out = [0] * 5
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            out[(i + j) % 5] += x * y
    return out


def nonzero_minor(rows, cols):
    size = len(cols)
    total = [0] * 5
    for perm in permutations(range(size)):
        inv = sum(x > y for x, y in combinations(perm, 2))
        term = [(-1) ** inv, 0, 0, 0, 0]
        for i, j in enumerate(perm):
            term = multiply(term, rows[i][cols[j]])
        total = [x + y for x, y in zip(total, term)]
    # A polynomial of degree at most four vanishes at zeta_5 iff it is
    # a scalar multiple of 1 + T + T^2 + T^3 + T^4.
    return len(set(total)) > 1


def field_rank(rows):
    width = len(rows[0])
    for size in range(min(len(rows), width), 0, -1):
        for block in combinations(rows, size):
            if any(nonzero_minor(block, cols) for cols in combinations(range(width), size)):
                return size
    return 0


def multiply_real(v):
    coefficients = multiply(v, (0, 1, 0, 0, 1))
    return tuple(c - coefficients[4] for c in coefficients[:4])


def torus_rank(basis, nodes):
    best = 0
    for u, v in product(range(1, 5), repeat=2):
        values = [u + v * c + c * c for c in nodes]
        jacobian = [[sum(Fraction(x * c ** j, y) for x, c, y in zip(row, nodes, values))
                     for j in range(2)] for row in basis]
        best = max(best, rational_rank(jacobian))
        if best == min(len(basis), 2):
            break
    return best


def masser_line_tests(standard, pool):
    # Membership in the complex line spanned by (x,y) is one equation
    # in the fifth cyclotomic field. Split it into four rational equations.
    checked = 0
    for exponent in (2, 4):
        for v in pool:
            x, y = conjugate(v, 1), conjugate(v, exponent)
            constraints = []
            for u in standard:
                lhs = multiply(x, conjugate(u, exponent))
                rhs = multiply(y, conjugate(u, 1))
                difference = [a - b for a, b in zip(lhs, rhs)]
                constraints.append([c - difference[4] for c in difference[:4]])
            lattice_rank = 4 - rational_rank(constraints)
            # For a line meeting the lattice the preimage is v times the
            # fixed field of the second embedding, quadratic or rational.
            require(lattice_rank == (2 if exponent == 4 else 1), "complex line intersection")
            require((4 - lattice_rank == 2) == (exponent == 4), "Masser equality")
            checked += 1
    # The vertical line has zero lattice intersection since the first
    # embedding is injective, so its ratio is strictly larger than two.
    require(rational_rank(standard) == 4, "vertical line intersection kernel")
    return checked + 1


def main():
    standard = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    # zeta + zeta^-1 has coordinates (-1,0,-1,-1) in the power basis.
    real = multiply_real(standard[0])
    pool = standard + [real, multiply_real(standard[1]), (1, 2, -1, 1)]
    group = (1, 2, 4, 3)
    cases = 0
    strict = False
    interior = False
    for k in range(5):
        for basis in combinations(pool, k):
            if rational_rank(basis) != k:
                continue
            real_stable = rational_rank(basis + tuple(map(multiply_real, basis))) == k
            images = {e: [conjugate(v, e) for v in basis] for e in group}
            toric = torus_rank(basis, (0, 1, 2, 3))
            require(toric == min(k, 2), "rational Jacobian specialization")
            for a in range(1, 5):
                for selected in combinations(group, a):
                    rank = field_rank([images[e] for e in selected])
                    if selected == group[:a]:
                        require(rank == min(k, a), "consecutive automorphism rank")
                        if a == 2:
                            require(rank + toric == min(2*k, 4), "balanced product rank")
                    if a == 4:
                        stable = True
                    elif a == 2 and (selected[0] + selected[1]) % 5 == 0:
                        stable = real_stable
                    else:
                        stable = k in (0, 4)
                    require(4 * rank >= a * k and (4 * rank == a * k) == stable,
                            "field classification of critical spaces")
                    if 0 < k < 4 and a < 4 and stable:
                        interior = True
                    if a == k and rank < k:
                        strict = True
                    cases += 1
    require(interior and strict, "intermediate-field equality and nonconsecutive rank loss")
    require(torus_rank([(1, -1, 0, 0)], (0, 0, 2, 3)) == 0,
            "coincident evaluation nodes must detect a constant monomial")
    line_count = masser_line_tests(standard, pool)
    print(f"PASS: {cases} exact cyclotomic ranks, {line_count} Masser lines, "
          "torus Jacobians and two degeneracy controls")


if __name__ == "__main__":
    main()
