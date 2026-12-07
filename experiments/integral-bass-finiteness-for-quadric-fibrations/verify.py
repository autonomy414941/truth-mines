"""Exact finite controls for reduced-norm lengths and the Cayley pencil."""

from itertools import product


def check(condition, explanation):
    if not condition:
        raise ArithmeticError(explanation)


def rank_mod_three(columns):
    basis = {}
    for column in columns:
        vector = [entry % 3 for entry in column]
        for index in range(len(vector)):
            value = vector[index]
            if value == 0:
                continue
            if index not in basis:
                inverse = pow(value, -1, 3)
                basis[index] = [(inverse * entry) % 3 for entry in vector]
                break
            vector = [(entry - value * pivot) % 3
                      for entry, pivot in zip(vector, basis[index])]
    return len(basis)


def regular_cokernel(coefficients, shift, precision):
    """Multiply in the quaternion order over F3[u]/u^precision.

    The basis is 1,i,j,ij with i^2=-1 and j^2=1+u.
    """
    dimension = 4 * precision
    columns = []
    for power in range(precision):
        for right in range(4):
            column = [0] * dimension
            for left, value in enumerate(coefficients):
                i, j = left % 2, left // 2
                k, ell = right % 2, right // 2
                sign = (-1) ** (j * k + i * k)
                basis = (i ^ k) + 2 * (j ^ ell)
                exponents = (0, 1) if j * ell else (0,)
                for extra in exponents:
                    total = power + shift + extra
                    if total < precision:
                        column[4 * total + basis] += sign * value
            columns.append(column)
    return dimension - rank_mod_three(columns)


def norm_controls():
    cases = 0
    for x in product(range(3), repeat=4):
        if not any(x):
            continue
        a, b, c, d = x
        at_zero = (a*a + b*b - c*c - d*d) % 3
        slope = -(c*c + d*d) % 3
        check(at_zero or slope, "test element has zero norm")
        valuation = int(at_zero == 0)
        for shift in range(3):
            norm_order = valuation + 2 * shift
            length = regular_cokernel(x, shift, precision=7)
            check(length == 2 * norm_order, "wrong reduced-norm multiplicity")
            cases += 1
    length = regular_cokernel((1, 0, 1, 0), 0, precision=7)
    check(length == 2 and length != 1, "negative control requires dividing residue length")
    return cases


def projective_points(q, variables):
    for pivot in range(variables):
        for suffix in product(range(q), repeat=variables-pivot-1):
            yield (0,) * pivot + (1,) + suffix


def pencil_controls():
    cases = 0
    detected_missing_weight = False
    for q in (2, 3, 5):
        space = list(projective_points(q, 3))
        lines = list(projective_points(q, 2))
        for coeffs in product(range(q), repeat=3):
            values = [(a*a + b*c,
                       coeffs[0]*a*c + coeffs[1]*b*b + coeffs[2]*c*c)
                      for a, b, c in space]
            base_locus = sum(x % q == 0 and y % q == 0 for x, y in values)
            incidence = sum((s*x + t*y) % q == 0
                            for s, t in lines for x, y in values)
            check(incidence == len(space) + q * base_locus, "pencil stratification")
            detected_missing_weight |= incidence != len(space) + base_locus
            cases += 1
    check(detected_missing_weight, "negative control must detect lost projective fiber")
    return cases


if __name__ == "__main__":
    print(f"PASS: {norm_controls()} quaternion length checks, "
          f"{pencil_controls()} finite-field pencils and two negative controls.")
