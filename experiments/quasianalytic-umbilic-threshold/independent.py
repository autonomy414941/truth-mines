"""Independent Fourier/mesh proof of the seed estimate and geometric controls."""

from fractions import Fraction
from math import comb, factorial, lcm


def check(condition, label):
    if not condition:
        raise ValueError(label)


def multiply(left, right):
    product = {}
    for i, a in left.items():
        for j, b in right.items():
            product[i + j] = product.get(i + j, 0) + a * b
    return product


def circle_average(numerator, denominator):
    # 2*denominator times D_t in the Fourier character ring.
    wave = {-2: numerator, -1: denominator - numerator,
            1: denominator - numerator, 2: numerator}
    square = multiply(wave, wave)
    radius = (2 * denominator) ** 2
    complement = {k: -v for k, v in square.items()}
    complement[0] += radius
    power = complement
    for _ in range(3):
        power = multiply(power, power)
    return Fraction(power[0], radius**8)


def mesh_certificate():
    # Interpolate in integer variable u=16t using the Newton series.
    samples = [circle_average(i, 16) for i in range(17)]
    differences = samples
    polynomial = {}
    falling = {0: 1}
    for order in range(17):
        coeff = differences[0] / factorial(order)
        for i, a in falling.items():
            polynomial[i] = polynomial.get(i, 0) + coeff * a
        differences = [b - a for a, b in zip(differences, differences[1:])]
        falling = multiply(falling, {1: 1, 0: -order})

    # Evaluate exactly on a finer mesh using only integer arithmetic in the loop.
    grid = 8192
    scaled = [polynomial[i] * Fraction(16, grid)**i for i in range(17)]
    denom = lcm(*(value.denominator for value in scaled))
    integers = [int(value * denom) for value in scaled]

    def at(j):
        value = 0
        for coeff in reversed(integers):
            value = value * j + coeff
        return Fraction(value, denom)

    for i, sample in enumerate(samples):
        check(at(i * (grid // 16)) == sample, "interpolation at coarse nodes")
    check(at(grid // 8) == circle_average(1, 8), "Fourier scaling")
    check(at(1) == circle_average(1, grid), "off-node interpolation")
    check(at(grid // 2) > Fraction(3, 8), "negative control: 3/8 is too small")
    values = [at(j) for j in range(grid + 1)]
    # |d/dt (1-D^2)^8| <= 16*|D|*|cos(2x)-cos(x)| <= 32.
    extension = Fraction(32, 2 * grid)
    check(min(values) - extension > 0, "positive denominator on continuum")
    upper = max(values) + extension
    check(upper < Fraction(2, 5), "uniform ray certificate")
    check(samples[0] == samples[-1] == Fraction(comb(16, 8), 2**16), "period doubling")
    return grid, upper


def geometric_controls():
    # At x=y=pi/4 the two A terms cancel; F_1 = F_0(2x,2y)/4.
    endpoint = Fraction(1, 16) * Fraction(1, 2)**2
    doubled = Fraction(1, 16)
    check(endpoint * 4 == doubled and endpoint * 2 != doubled, "amplitude at the seam")
    # With coupling removed Q=A''(x)+A''(y) on the diagonal changes sign.
    mean = circle_average(0, 1)
    check(2 * (1 - 1 / mean) < 0 < 2, "uncoupled diagonal has a zero")
    # Exact product Hessian identity for D*rho, tested in the independent
    # formal variables z and v=conj(z), D=1+z*v.
    for a in range(2, 9):
        for b in range(6):
            z, v = 2, 3
            direct = a * (a - 1) * z**(a - 2) * v**b + (a + 1) * a * z**(a - 1) * v**(b + 1)
            ordinary = a * (a - 1) * z**(a - 2) * v**b
            correction = 2 * v * a * z**(a - 1) * v**b
            check(direct == (1 + z * v) * ordinary + correction, "support Hessian")
            check(direct != (1 + z * v) * ordinary - correction, "wrong connection sign")
    # In the pole chart, z v times h(1/z,1/v) cancels the first derivative.
    # Check this on monomials h(W,U) at two independent formal variable values.
    z, v = Fraction(2, 3), Fraction(3, 5)
    for a in range(2, 9):
        for b in range(6):
            direct = (1 - a) * (-a) * z**(-1 - a) * v**(1 - b)
            h_ww = a * (a - 1) * (1 / z)**(a - 2) * (1 / v)**b
            check(direct == v * z**-3 * h_ww, "pole-chart cancellation")
            check(direct != z * v**-3 * h_ww, "opposite winding rejected")
    # h(W)=Re(W^2), W=z^(-m). Direct differentiated monomial vs the two terms.
    for k in range(1, 25):
        m = Fraction(k, 2)
        direct = Fraction(k * (k + 1), 2)
        check(direct == m**2 + m * (m + 1), "pullback second derivative")
        check(direct != m**2, "discarding the first derivative changes the answer")


def scale_controls():
    # A positive tail U and A=-U' give Phi=U^(-k/2). Pick a square
    # U to keep the inverse derivative rational even at half-integer p.
    for k in range(1, 17):
        for t in (Fraction(1, 3), Fraction(3, 5)):
            a = Fraction(2, 7)
            phi_prime = k * a / (2 * t**(k + 2))
            inverse = 2 * t**(k + 2) / (k * a)
            check(phi_prime * inverse == 1, "local inverse derivative")
            check(inverse * (a / t**(k + 2)) == Fraction(2, k),
                  "available pole-chart radius")
            check(inverse * (a / t**k) != Fraction(2, k), "lost pullback power")
    # The borderline weight m_n=1 has divergent condensation blocks
    # while m_n=n! has summable ordinary Carleman ratios.
    for j in range(6):
        block = range(2**j, 2**(j + 1))
        check(sum(Fraction(1, n) for n in block) >= Fraction(1, 2), "analytic boundary")
        check(sum(Fraction(1, n * n) for n in block) <= Fraction(1, 2**j),
              "Gevrey two admits a finite radial budget")


if __name__ == "__main__":
    size, upper = mesh_certificate()
    geometric_controls()
    scale_controls()
    cap = -(-upper.numerator * 1000000 // upper.denominator)
    print(f"{size + 1} exact Fourier mesh values; continuum upper bound <= {cap}/1000000 < 2/5.")
    print("Seam, coupling, pullback and support-function controls pass.")
