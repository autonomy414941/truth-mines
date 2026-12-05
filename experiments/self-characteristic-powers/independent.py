"""Independent binomial-series and moment-matrix checks in the y coordinate."""

from fractions import Fraction as Fr
from math import factorial


def require(name, result):
    if not result:
        raise ValueError(name)


def smul(a, b, N):
    out = [Fr(0)] * N
    for i in range(min(N, len(a))):
        for j in range(min(N - i, len(b))):
            out[i + j] += a[i] * b[j]
    return out


def binom_half(n):
    out = Fr(1)
    for j in range(n):
        out = out * (Fr(1, 2) - j) / (j + 1)
    return out


def sqrt_series(Q, N):
    """sqrt(Q(t)) mod t^N for Q(0) = 1 via the binomial series in u = Q - 1."""
    u = [Fr(0)] + [Fr(x) for x in Q[1:]]
    out, power = [Fr(0)] * N, [Fr(1)] + [Fr(0)] * (N - 1)
    for n in range(N):
        out = [o + binom_half(n) * w for o, w in zip(out, power)]
        power = smul(power, u, N)
    return out


def exp_series(alpha, N):
    return [Fr(alpha) ** k / factorial(k) for k in range(N)]


def sqrt_taylor(c, N=6):
    b = sqrt_series([Fr(1), -3 * Fr(c), Fr(c)], N)
    return b, smul(exp_series(Fr(-1, 4), N), b, N)


def moments(a):
    return [(-1) ** k * factorial(2 * k) * a[k] for k in range(len(a))]


def hankel(m_even):
    K = len(m_even)

    def mm(n):
        return m_even[n // 2] if n % 2 == 0 else Fr(0)
    return [[mm(i + j) for j in range(K)] for i in range(K)]


def ldl_pivots(H):
    """Exact LDL^T pivots, stopping at the first non-positive one."""
    A = [row[:] for row in H]
    piv = []
    for k in range(len(A)):
        piv.append(A[k][k])
        if A[k][k] <= 0:
            break
        for i in range(k + 1, len(A)):
            f = A[i][k] / A[k][k]
            for j in range(k, len(A)):
                A[i][j] -= f * A[k][j]
    return piv


def qform(H, x):
    return sum(Fr(x[i]) * H[i][j] * x[j] for i in range(len(x)) for j in range(len(x)))


def check_moments():
    c = Fr(1, 3)
    polynomial = [Fr(1), -1, c]
    b, a = sqrt_taylor(c)
    require("square-root polynomial", smul(b, b, 6) == polynomial + [0] * 3)
    require("square-root coefficients", a == [
        Fr(1), Fr(-3, 4), Fr(19, 96), Fr(-1, 128), Fr(131, 18432), Fr(727, 368640)])
    m = moments(a)
    require("even moments", m == [
        Fr(1), Fr(3, 2), Fr(19, 4), Fr(45, 8), Fr(4585, 16), Fr(-229005, 32)])
    test = [0, 19, 0, -6, 0, 0]
    matrix = hankel(m)
    require("sixth-order sign obstruction", qform(matrix, test) == -339)
    require("indefinite moment matrix", ldl_pivots(matrix) == [
        Fr(1), Fr(3, 2), Fr(5, 2), Fr(-113, 12)])
    _, gaussian = sqrt_taylor(Fr(0))
    control = hankel(moments(gaussian))
    require("positive Gaussian pivots",
            ldl_pivots(control) == [Fr(factorial(k), 2**k) for k in range(6)])
    require("Gaussian sign control", qform(control, test) == 77)
    print("tenth moment = -229005/32; sixth-order Gram form = -339; Gaussian control = 77")


def spectral_minimum(r, beta):
    # The Fourier density of g has the sign of 4*r*v^2 + 2*beta*v + 1 - 2*r.
    if r < 0 or (r == 0 and beta != 0):
        return None
    if r == 0:
        return Fr(1)
    v = -beta / (4*r)
    return 4*r*v*v + 2*beta*v + 1 - 2*r


def image(r, beta):
    return 2*r*r / (2 - 2*r + 3*r*r + beta*beta)


def check_generators():
    endpoint = Fr(2, 7)
    # Both sides after clearing the denominator have degree at most two
    # in each variable. Three distinct rational nodes per axis suffice.
    for r in (Fr(0), Fr(1, 4), Fr(1, 2)):
        for beta in (Fr(-1), Fr(0), Fr(1)):
            den = 2 - 2*r + 3*r*r + beta*beta
            require("endpoint polynomial identity",
                    7*den*(endpoint-image(r, beta)) == 4*(1-2*r)*(1+r) + 2*beta*beta)
    require("attained right endpoint", spectral_minimum(Fr(1, 2), 0) == 0
            and image(Fr(1, 2), 0) == endpoint)
    require("constant or unbounded spectrum", spectral_minimum(Fr(0), 0) == 1
            and spectral_minimum(Fr(0), 1) is None and spectral_minimum(Fr(-1), 0) is None)
    r, beta = Fr(1, 4), Fr(1, 2)
    require("complex generator with positive spectrum",
            spectral_minimum(r, beta) == Fr(1, 4) and image(r, beta) == Fr(2, 31))
    # The output can be a density even when the proposed input fails Bochner positivity.
    require("real signed input", spectral_minimum(Fr(2, 3), 0) == -Fr(1, 3)
            and image(Fr(2, 3), 0) == Fr(4, 9))
    require("complex signed input", spectral_minimum(Fr(1, 2), Fr(1, 2)) == -Fr(1, 8)
            and image(Fr(1, 2), Fr(1, 2)) == Fr(1, 4))
    print("generator maximum = 2/7; real and complex signed-input controls passed")


if __name__ == "__main__":
    check_moments()
    check_generators()
