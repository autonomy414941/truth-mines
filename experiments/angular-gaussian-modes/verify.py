"""Certify curvature signs and meridian comparisons by rational interval arithmetic."""

from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod


def require(condition, label):
    if not condition:
        raise ValueError(label)


def check(transverse, expected_multiplicity):
    d = len(transverse) + 1
    require(prod(transverse) == 1, "unit covariance determinant")
    require(transverse.count(max(transverse)) == expected_multiplicity, "multiplicity")

    # With alpha=1, R=M_d/M_(d-1) is positive and R^2 <= d+R at
    # the north pole, R^2 <= d-R at the south pole (Cauchy-Schwarz).
    # Both quadratics are increasing beyond the respective test points.
    require(3**2 > d + 3 and 2**2 > d - 2, "strict ratio upper bounds")

    # The geodesic second derivative divided by the positive M_(d-1)
    # at a pole is d-(d +/- R)/rho in any transverse rho direction.
    for pole, (lo, hi) in (("north", (d, d + 3)), ("south", (d - 2, d))):
        largest = max(transverse)
        smallest = min(transverse)
        ascent = d - hi / largest
        descent = d - lo / smallest
        require(ascent > 0 and descent < 0, "opposite curvatures on the sphere")
        print(f"d={d} {pole}: curvature > {ascent} and < {descent}")
    print(f"d={d}: modal eigensphere dimension {expected_multiplicity - 1}")


# Round outwards after a completed integral, so values used as new
# parameters have bounded denominators. All endpoints are exact fractions.
GRID = 10**45


def rounded(lo, hi):
    return Fraction((lo * GRID).__floor__(), GRID), Fraction((hi * GRID).__ceil__(), GRID)


def atan_bounds(q):
    terms = [Fraction((-1)**k, (2*k+1) * q**(2*k+1)) for k in range(42)]
    partial = sum(terms)
    return partial, partial + Fraction(1, 85 * q**85)


# Machin's identity pi = 16 atan(1/5) - 4 atan(1/239).
a_lo, a_hi = atan_bounds(5)
b_lo, b_hi = atan_bounds(239)
PI = rounded(16*a_lo - 4*b_hi, 16*a_hi - 4*b_lo)


def sqrt_floor(x):
    return Fraction(isqrt((x * GRID**2).__floor__()), GRID)


def untilted(j, precision):
    if j % 2:
        lo = hi = 1 / precision
    else:
        lo = sqrt_floor(PI[0] / (2*precision))
        hi = sqrt_floor(PI[1] / (2*precision)) + Fraction(1, GRID)
    for k in range(j % 2, j, 2):
        factor = (k+1) / precision
        lo, hi = lo * factor, hi * factor
    return lo, hi


@lru_cache(maxsize=512)
def moment(j, precision, tilt):
    """Enclose the radial integral by summing the two Taylor parities."""
    precision, tilt = Fraction(precision), Fraction(tilt)
    require(j >= 0 and precision > 0, "integrable moment")
    lo = hi = 0
    for parity in (0, 1):
        # Relative to the untilted (j+parity)-moment the first
        # exponential Taylor coefficient is 1 or |tilt|.
        k = parity
        term = abs(tilt)**k
        total = 0
        while True:
            total += term
            ratio = tilt**2 * (j+k+1) / (precision * (k+1) * (k+2))
            term *= ratio
            # Subsequent two-step ratios decrease with k.
            if ratio < 1 and term / (1-ratio) < Fraction(1, GRID):
                tail = term / (1-ratio)
                break
            k += 2
        base_lo, base_hi = untilted(j+parity, precision)
        part_lo, part_hi = total*base_lo, (total+tail)*base_hi
        if tilt < 0 and parity:
            lo, hi = lo-part_hi, hi-part_lo
        else:
            lo, hi = lo+part_lo, hi+part_hi
    return rounded(lo, hi)


def threshold(d, b):
    lo, hi = moment(d+1, 1, b)
    den_lo, den_hi = moment(d-1, 1, b)
    return rounded(lo/(d*den_hi), hi/(d*den_lo))


def density(d, t, a):
    precision = a + (1-a)*t*t
    return moment(d-1, precision, t)


def certify_moments():
    for d in range(2, 6):
        for b in (-1, 0, 1):
            lower, upper = moment(d-1, 1, b)
            x, y = moment(d, 1, b)
            z, w = moment(d+1, 1, b)
            rhs_lo = d*lower + min(b*x, b*y)
            rhs_hi = d*upper + max(b*x, b*y)
            require(z <= rhs_hi and rhs_lo <= w, "IBP enclosure overlap")
            require(max(w-z, rhs_hi-rhs_lo) < Fraction(1, 10**40), "IBP precision")
            require(y*y < lower*z, "strict Cauchy-Schwarz")
        require(threshold(d, -1)[1] < 1 < threshold(d, 1)[0], "threshold ordering")
    print("Dimensions 2 through 5: signed IBP and strict moment bounds")


def certify_equalities():
    for d in range(3, 6):
        for pole in (-1, 1):
            lo, hi = threshold(d, pole)
            # Exact equality parameter rho=H. A determinant-one transverse
            # spectrum is (rho, 1/rho, 1, ...). Density decreases with a.
            t = pole * (1 - Fraction(1, 4096))
            near_lo = density(d, t, 1/lo)[0]
            near_hi = density(d, t, 1/hi)[1]
            pole_lo, pole_hi = moment(d-1, 1, pole)
            gap = pole_lo-near_hi if pole == 1 else near_lo-pole_hi
            require(gap > Fraction(1, 10**10), "strict density at equality")
    print("Six exact threshold parameters: inward density gaps exceed 1e-10")


def certify_examples():
    for d in (2, 3, 4, 5):
        if d == 2:
            values = [density(d, t, 1) for t in (-1, 0, 1)]
            require(all(x[1] < y[0] for x, y in zip(values, values[1:])), "circle")
            continue
        transverse = (Fraction(1, 4**(d-2)),) + (Fraction(4),)*(d-2)
        check(transverse, d-2)
        require(prod(transverse) == 1, "model determinant")
        require(threshold(d, 1)[1] < 4, "top variance supercritical")
        require(min(transverse) < threshold(d, -1)[0], "bottom variance subcritical")
        # Meridians toward both eigenspaces in the same northern neighborhood.
        t = 1 - Fraction(1, 1000)
        north_lo, north_hi = moment(d-1, 1, 1)
        ridge = density(d, t, 1/max(transverse))
        trough = density(d, t, 1/min(transverse))
        require(ridge[0] > north_hi, "ascent from north")
        require(trough[1] < north_lo, "descent rejects the local-minimum prediction")
        print(f"d={d}: certified ascent and descent; top multiplicity {d-2}")


def certify_stationary_latitudes():
    # This determinant-one spectrum has a northern saddle circle in
    # the variance-two eigenspace, besides maxima and minima.
    d = 5
    spectrum = (Fraction(1, 32), Fraction(2), Fraction(2), Fraction(8))
    require(prod(spectrum) == 1, "mixed spectrum")
    brackets = (
        (spectrum[0], -Fraction(1, 10), Fraction(0), -1),
        (spectrum[1], Fraction(1, 2), Fraction(3, 4), 1),
        (spectrum[-1], Fraction(1, 10), Fraction(1, 4), 1),
    )
    for rho, left, right, left_sign in brackets:
        a = 1/rho
        for t, sign in ((left, left_sign), (right, -left_sign)):
            D = a + (1-a)*t*t
            j_lo, j_hi = moment(d, D, t)
            k_lo, k_hi = moment(d+1, D, t)
            c = (1-a)*t
            lo = j_lo - max(c*k_lo, c*k_hi)
            hi = j_hi - min(c*k_lo, c*k_hi)
            require(lo > 0 if sign > 0 else hi < 0, "certified derivative sign")
    print("Mixed spectrum: three disjoint brackets, including a saddle circle")


if __name__ == "__main__":
    certify_moments()
    certify_equalities()
    certify_examples()
    certify_stationary_latitudes()
