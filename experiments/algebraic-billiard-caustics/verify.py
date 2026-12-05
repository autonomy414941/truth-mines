"""Exact checks for the planar algebraic string construction."""

from fractions import Fraction as F
from math import comb, factorial


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def product(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def integral(coefficients):
    return sum(2 * F(coefficients[k], k + 1) for k in range(0, len(coefficients), 2))


def jet(r, first, second):
    # Set x=h*u in the symmetric string integral. Independently expand cos(hu)/cos(h).
    radius = product(
        product([r, first, second / 2], [r, first, second / 2]), [r, first, second / 2]
    )
    cosine = [
        F((-1) ** (k // 2), factorial(k)) if k % 2 == 0 else F(0) for k in range(5)
    ]
    reciprocal = [F(1)]
    for k in range(1, 5):
        reciprocal.append(-sum(cosine[j] * reciprocal[k - j] for j in range(1, k + 1)))

    def slack_coefficient(order):
        polynomial = [F(0)] * order
        for i in range(order):
            for j in range(order - i):
                k = order - 1 - i - j
                if j + k:
                    polynomial[i + j] += radius[i] * cosine[j] * reciprocal[k]
        return integral(polynomial)

    displacement = [F(0), 2 * r, F(0), second / 3]
    cubic = product(product(displacement, displacement), displacement)
    check(slack_coefficient(3) == cubic[3] / 12, "cubic string slack")
    check(slack_coefficient(4) == cubic[4] / 12, "symmetric parity")
    order_five = (slack_coefficient(5) - cubic[5] / 12) / (2 * r) ** 5
    y = 1 / r**2
    y_second = 6 * first**2 / r**4 - 2 * second / r**3
    check(order_five == (y_second + 4 * y) / 480, "ellipse differential invariant")
    return order_five


def remove_zeros(p):
    while p and not p[-1]:
        p.pop()
    return p


def quotient_remainder(a, b, prime=None):
    a = remove_zeros(a[:])
    while len(a) >= len(b):
        lead = a[-1] * pow(b[-1], -1, prime) % prime if prime else F(a[-1], b[-1])
        offset = len(a) - len(b)
        for j, coefficient in enumerate(b):
            a[offset + j] -= lead * coefficient
            if prime:
                a[offset + j] %= prime
        remove_zeros(a)
    return a


def mode_polynomial(n):
    # Imaginary part of (1+i*t)^n divided by t, minus n times the real part.
    coefficients = []
    for k in range(1, n // 2 + 1):
        odd = comb(n, 2 * k + 1) if 2 * k + 1 <= n else 0
        coefficients.append((-1) ** k * (odd - n * comb(n, 2 * k)))
    return coefficients  # The trivial t^2 factor has been removed, variable now t^2.


def sturm_positive(p):
    chain = [p, [k * p[k] for k in range(1, len(p))]]
    while chain[-1]:
        chain.append([-x for x in quotient_remainder(chain[-2], chain[-1])])

    def variations(endpoint):
        signs = [row[endpoint] > 0 for row in chain[:-1] if row[endpoint]]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    return variations(0) - variations(-1)


def contact_derivatives():
    # Evaluate endpoint derivatives independently from the two tangent lengths.
    def det(a, b):
        return a[0] * b[1] - a[1] * b[0]

    def geometry(u, amplitude):
        x, y = (1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)
        normal, tangent = (x, y), (-y, x)
        cos_four, sin_four = 1 - 8 * x * x * y * y, 4 * x * y * (x * x - y * y)
        support, derivative = 1 + amplitude * cos_four, -4 * amplitude * sin_four
        point = tuple(support * n + derivative * t for n, t in zip(normal, tangent))
        return point, normal, tangent, 1 - 15 * amplitude * cos_four

    checked, distinguishes_contacts = 0, False
    for amplitude in (F(0), F(1, 40), F(-1, 60)):
        for u in (F(-1, 3), F(0), F(1, 8)):
            for v in (F(1, 4), F(2, 3), F(1)):
                qa, na, ta, ra = geometry(u, amplitude)
                qb, nb, tb, rb = geometry(v, amplitude)
                q = tuple(b - a for a, b in zip(qa, qb))
                sine = det(ta, tb)
                cosine = sum(a * b for a, b in zip(na, nb))
                half = sine / (1 + cosine)
                minus, plus = det(q, tb) / sine, det(ta, q) / sine
                total = minus + plus
                # Differentiate (det(q,Tb)+det(Ta,q))/sin(b-a) and subtract the arc length.
                left = (-ra * sine - det(na, q) + total * cosine) / sine + ra
                right = (rb * sine - det(q, nb) - total * cosine) / sine - rb
                check(
                    left == -minus * half and right == plus * half,
                    "slack endpoint derivatives",
                )
                distinguishes_contacts |= minus != plus
                checked += 1
    check(
        distinguishes_contacts,
        "asymmetric control distinguishes the two contact lengths",
    )
    return checked


def contact_fiber():
    # A specialization of Q(i,sqrt(5),sqrt(6)) checks extra complex tangents.
    prime, imaginary, root_five, root_six = 101, 91, 56, 62
    check(
        all(
            (x * x - y) % prime == 0
            for x, y in [(imaginary, -1), (root_five, 5), (root_six, 6)]
        ),
        "specialization",
    )

    def residue(a, b):
        return a * pow(b, -1, prime) % prime

    amplitude = residue(1, 10**12)
    unit = residue(3 + 4 * imaginary, 5)

    def point(w):
        return (
            w + residue(amplitude, 2) * (-3 * pow(w, 5, prime) + 5 * pow(w, -3, prime))
        ) % prime

    mean = residue(1, root_six)
    inner_amplitude = -9 * amplitude * mean
    # Clear 2*w^4 from X dot N(w) - g(w).
    poly = [0] * 9
    poly[0] = poly[8] = -inner_amplitude % prime
    poly[3], poly[4], poly[5] = (
        point(unit),
        -2 * mean % prime,
        point(pow(unit, -1, prime)),
    )
    roots = [
        unit * residue(1 + sign * imaginary * root_five, root_six) % prime
        for sign in [-1, 1]
    ]
    for w in roots:
        check(sum(c * w**k for k, c in enumerate(poly)) % prime == 0, "real branches")
    check(
        roots[0] != roots[1] and roots[0] * roots[1] % prime == unit**2 % prime,
        "reflection swaps supporting lines",
    )
    a, b = poly, [(k * poly[k]) % prime for k in range(1, len(poly))]
    while b:
        a, b = b, quotient_remainder(a, b, prime)
    check(len(a) == 1, "simple contact fiber")

    def reflected(sign):
        return [
            poly[k] * pow(sign * unit**2, k, prime) % prime for k in range(8, -1, -1)
        ]

    both = product(reflected(1), reflected(-1))
    check(
        quotient_remainder(both, poly, prime),
        "reflection fails on the entire complex fiber",
    )


def main():
    for r in [F(1), F(5, 7), F(9, 4)]:
        for first in [F(0), F(1, 3), F(-2)]:
            for second in [F(1), F(0), F(-1, 4)]:
                jet(r, first, second)
    check(jet(F(1), F(0), F(0)) != jet(F(1), F(0), F(1)), "varying fifth-order jet")
    for n in range(2, 27):
        check(sturm_positive(mode_polynomial(n)) == n // 2 - 1, f"mode {n}")
    p = mode_polynomial(4)
    check(p[0] + 5 * p[1] == 0 and p[0] + 4 * p[1] != 0, "exact and wrong angles")
    check(9 * F(1, 10**12) < F(1, 10 * 25 * 32**4), "oval regularity bound")
    endpoints = contact_derivatives()
    contact_fiber()
    print(
        f"PASS: 27 curvature jets, {endpoints} contact pairs, 25 Sturm counts, explicit branches and complex-fiber control"
    )


if __name__ == "__main__":
    main()
