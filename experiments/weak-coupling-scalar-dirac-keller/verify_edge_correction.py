"""Exact finite calibrations of the scalar Dirac Keller edge expansion."""

from fractions import Fraction as F
from itertools import permutations
from math import comb


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def moment(weight_power, even_degree):
    """Integral of t**(2j) against normalized (1-t*t)**s on [-1,1]."""
    if weight_power.denominator == 1:
        order = int(weight_power)

        def integral(j):
            return sum(
                F((-1)**i * comb(order, i), 2 * (i + j) + 1)
                for i in range(order + 1)
            )

        return integral(even_degree) / integral(0)
    value = F(1)
    for j in range(1, even_degree + 1):
        value *= (2*j - 1) / (2*j + 2*weight_power + 1)
    return value


def check_budget_calibration():
    # In the exact budget, kappa^{-1} contributes 1/4 and
    # (1-nu*t*t)^{-p} contributes p*t*t/2 in units of Delta/m.
    exponents = [F(i) for i in range(2, 19)] + [F(3, 2), F(7, 3), F(11, 4)]
    for p in exponents:
        budget_term = p * moment(p - 1, 1) / 2
        inverse_power = p - F(1, 2)
        exact_ratio = (F(1, 4) + budget_term) / inverse_power

        second = moment(p - 2, 1)
        fourth = moment(p - 2, 2)
        profile_ratio = (second + p * (second - fourth) / (p - 1)) / 2
        closed_ratio = (4*p + 1) / (2 * (2*p - 1) * (2*p + 1))
        require(exact_ratio == profile_ratio == closed_ratio, f"budget at p={p}")
        require(exact_ratio != budget_term / inverse_power, "omitted kappa correction")
        wrong_mass_sign = (second - p * (second - fourth) / (p - 1)) / 2
        require(exact_ratio != wrong_mass_sign, "electrostatic sign survived")
    return len(exponents)


def matvec(rows, vector):
    return [sum(x * y for x, y in zip(row, vector)) for row in rows]


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def truncated_product(left, right, degree):
    product = {}
    for i, x in left.items():
        for j, y in right.items():
            if i + j <= degree:
                product[i+j] = product.get(i+j, 0) + x*y
    return product


def determinant_coefficients(matrix, degree):
    """Leibniz determinant in the truncated polynomial ring Q[h]/(h^{degree+1})."""
    size = len(matrix)
    result = [F(0)] * (degree + 1)
    for cols in permutations(range(size)):
        inversions = sum(c > d for i, c in enumerate(cols) for d in cols[i+1:])
        term = {0: (-1)**inversions}
        for row, col in enumerate(cols):
            term = truncated_product(term, matrix[row][col], degree)
        for i, c in term.items():
            result[i] += c
    return result


def block_characteristic(mass, energy, potential, kinetic, correction):
    # H(h) - (m-E*h^2+C*h^4) in upper/lower block order.
    size = len(potential)
    matrix = [[{} for _ in range(2*size)] for _ in range(2*size)]
    for i, value in enumerate(potential):
        matrix[i][i] = {2: energy-value, 4: -correction}
        matrix[size+i][size+i] = {0: -2*mass, 2: energy+value, 4: -correction}
        for j in range(size):
            matrix[size+i][j] = {1: kinetic[i][j]}
            matrix[j][size+i] = {1: kinetic[i][j]}
    return determinant_coefficients(matrix, 6)


def check_matrix_model(mass, q, kinetic):
    energy = F(7)
    a = 1 / (2*mass)
    tq = matvec(kinetic, q)
    lap_q = matvec(zip(*kinetic), tq)
    potential = [energy + a * z / x for z, x in zip(lap_q, q)]
    require(min(potential) > 0 and len(set(potential)) == 2, "model fixture")
    q_norm = dot(q, q)
    correction = a*a * sum(
        (energy + w) * z*z for w, z in zip(potential, tq)
    ) / q_norm
    coeffs = block_characteristic(mass, energy, potential, kinetic, correction)
    require(not any(coeffs), "fourth-order eigenvalue fails determinant test")
    for wrong in (0, -correction, 2*correction):
        bad = block_characteristic(mass, energy, potential, kinetic, wrong)
        require(not any(bad[:6]) and bad[6] != 0, "undetected wrong coefficient")

    for h in (F(1, 7), F(2, 9), F(3, 11)):
        lam = mass - h*h*energy
        lower = [h*a*z for z in tq]
        upper_image = [
            (mass-h*h*w)*x + h*y
            for w, x, y in zip(potential, q, matvec(zip(*kinetic), lower))
        ]
        lower_image = [h*z + (-mass+h*h*w)*y for z, w, y in zip(tq, potential, lower)]
        require(upper_image == [lam*x for x in q], "upper trial residual")
        residual = [z - lam*y for z, y in zip(lower_image, lower)]
        expected = [h**3*a*(energy+w)*z for w, z in zip(potential, tq)]
        require(residual == expected, "lower trial residual")
        defect = dot(upper_image, upper_image) + dot(lower_image, lower_image)
        defect -= lam*lam * (q_norm + dot(lower, lower))
        require(defect == 2*lam*h**4*correction*q_norm + dot(residual, residual),
                "trial Rayleigh norm")

        for w in potential:
            z = energy + w
            den = 2*mass - h*h*z
            remainder = 1/den - a - h*h*a*a*z
            require(remainder == h**4*a*a*z*z/den, "Schur reciprocal")
            require(1/den - a + h*h*a*a*z != remainder, "undetected Schur sign")


def main():
    calibrations = check_budget_calibration()
    cases = 0
    for mass in (F(1), F(3, 2), F(5, 3)):
        for q in ([F(2), F(3)], [F(4), F(7)]):
            for kinetic in ([[1, -1], [0, 1]], [[2, -1], [1, -1]]):
                check_matrix_model(mass, q, kinetic)
                cases += 1
    print(f"PASS: {calibrations} exact one-dimensional budget/profile calibrations.")
    print(f"PASS: {cases} block characteristic polynomials, trial residuals, "
          "Schur remainders and negative controls.")


if __name__ == "__main__":
    main()
