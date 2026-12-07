"""Exact controls for the quadratic Kreiss bounds. Run without arguments."""

from fractions import Fraction as Q
from itertools import product
from math import comb


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def bernstein(coefficients, left, right):
    """Convert ascending power coefficients to Bernstein coefficients on an interval."""
    degree = len(coefficients) - 1
    local = [
        (right - left) ** j * sum(
            coefficients[i] * comb(i, j) * left ** (i - j)
            for i in range(j, degree + 1)
        )
        for j in range(degree + 1)
    ]
    return [
        sum(local[j] * Q(comb(k, j), comb(degree, j)) for j in range(k + 1))
        for k in range(degree + 1)
    ]


def endpoint_certificates():
    # At ell=0 certify four times the margin; at ell=1 certify the margin.
    margins = ([3, -8, 4, 8, -6, 0, 4, 0, -1], [1, -2, 0, 2, 1])
    for coefficients in margins:
        for j in range(4):
            bounds = bernstein(coefficients, Q(j, 4), Q(j + 1, 4))
            require(min(bounds) > 0, "nonpositive endpoint certificate")
    x = Q(1, 2)
    require((1 - x) * (1 + x) ** 3 > Q(5, 3), "false smaller envelope passed")
    for a, b, bound in [(Q(8, 81), Q(1, 16), Q(11443, 2430)),
                        (Q(27, 256), Q(2, 81), Q(128599, 25920))]:
        require(8 * (Q(35, 6) * a + Q(1, 5) * b) == bound < 5, "Banach envelope")
    require((Q(35, 6) - 3) ** 2 > 8 > (3 - Q(1, 5)) ** 2, "radical enclosure")


def radial_factorization():
    # After h=H^2 and h+D=J^2 the degrees in H,J,ell are at most 6,6,2.
    # Equality on this tensor grid certifies the cleared polynomial identity.
    for h, j, ell in product(range(7), range(7), range(3)):
        left = ell * (h**4 + h*h*j*j) + 2*h**3*j
        right = ell * (j**4 + h*h*j*j) + 2*h*j**3
        target = h*h*j*j * (2*h*j + ell*(h*h + j*j))**2
        require(left * right == target, "radial factorization")


def resolvent_determinant(b, k, s):
    # Sign of the triangular PSD determinant, multiplied by s^4 |z|^4.
    return (k*k*(1+s)**2 - s*s)**2 - k*k*s*s*b*b


def square_zero():
    for b in [Q(5, 2), Q(19, 7), Q(4), Q(9), Q(101)]:
        k = (b*b + 4) / (4*b)
        ell = (b*b - 4) / (b*b + 4)
        require(ell*ell == 1 - 1/(k*k) and b == 2*k*(1+ell), "nilpotent law")
        for s in [Q(1, 5), Q(1), 1/ell, Q(97)]:
            slack = k * (2 + 1/s + ell*ell*s) - b
            require(slack == k * (1-ell*s)**2/s, "perfect square slack")
            require(resolvent_determinant(b, k, s) >= 0, "resolvent sign")
        require(resolvent_determinant(b, k, 1/ell) == 0, "missing contact radius")
        require(resolvent_determinant(b, (1+k)/2, 1/ell) < 0, "smaller K accepted")
    for n in range(2, 34):
        b = 4*n
        ratio = Q(4*b*b, b*b+4)
        require(4-Q(1, n) < ratio < 4, "sharp multiplier sequence")
    require(resolvent_determinant(2, 1, 37) > 0, "K=1 extremizer")
    require(resolvent_determinant(Q(21, 10), 1, 20) < 0, "false K=1 witness")


def mul(mat, other):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*other)) for row in mat)


def triangular_controls():
    diagonal = [Q(-1), Q(-2, 3), Q(0), Q(1, 3), Q(3, 4), Q(1)]
    for a, c in product(diagonal, repeat=2):
        b = Q(7, 3)
        mat = ((a, b), (0, c))
        power = ((1, 0), (0, 1))
        for k in range(1, 9):
            power = mul(power, mat)
            q = sum(a**(k-1-j)*c**j for j in range(k))
            require(power == ((a**k, b*q), (0, c**k)), "divided difference")
            require((a-c)*q == a**k-c**k, "cancellation identity")
    # Realify a conjugate pair on the unit circle. Its divided difference is real.
    a, b = Q(3, 5), Q(4, 5)
    conjugate_pair = ((a, -b, 1, 0), (b, a, 0, 1),
                      (0, 0, a, b), (0, 0, -b, a))
    power = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    real, imag = 1, 0
    for _ in range(8):
        power = mul(power, conjugate_pair)
        real, imag = a*real-b*imag, b*real+a*imag
        require(power == ((real, -imag, imag/b, 0), (imag, real, 0, imag/b),
                          (0, 0, real, imag), (0, 0, -imag, real)),
                "conjugate eigenvalues and cancellation")
    # The fixed-K extremizer peaks at k=1, but individual matrices can peak later.
    a = Q(3, 4)
    mat = ((a, 2), (0, a))
    require(mul(mat, mat)[0][1] > a+2, "later-power control")


def main():
    endpoint_certificates()
    radial_factorization()
    square_zero()
    triangular_controls()
    print("PASS: exact endpoint certificates, radial identity, extremizers, "
          "divided differences and negative controls")


if __name__ == "__main__":
    main()
