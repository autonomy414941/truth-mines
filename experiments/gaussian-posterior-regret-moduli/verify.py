"""Exact finite checks for the Gaussian posterior-mean modulus proofs."""

from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def oscillation():
    # Variable x = 2v/pi. Differentiate the generating function at x=0.
    r, prefactor = Q(63, 65), Q(16, 65)
    require(r*r + prefactor*prefactor == 1, "packet normalization")
    last_value, value = 0, Q(1)
    last_slope, slope = 0, Q(0)
    signed_slope = Q(0)
    real_argument_slope = Q(0)
    norm_squared = Q(0)
    for j in range(257):
        if j % 2:
            coefficient = prefactor * (-1)**(j//2) * r**j
            signed_slope += coefficient * slope
            norm_squared += coefficient**2
            real_argument_slope += prefactor * r**j * slope
        next_value = -j * last_value / Q(j+1)
        next_slope = (value - j * last_slope) / (j+1)
        last_value, value = value, next_value
        last_slope, slope = slope, next_slope
    require(2 < signed_slope < Q(21, 10), "oscillatory packet slope")
    require(0 < norm_squared < 1, "orthogonal packet norm")
    require(0 < real_argument_slope < Q(1, 4), "real generating argument control")


def crossing_gaussians():
    for b, m in [(Q(7, 2), Q(3, 2)), (Q(8, 3), Q(5)), (Q(5), Q(9, 4))]:
        center = b*m
        log_weight = -(2*b-2)*m**2
        for v in [Q(-1), Q(-2, 7), Q(0), Q(3, 8), Q(1)]:
            x = center + v/m
            envelope = -center**2/2 - v**2/(2*m**2)
            left = -x**2/2
            right = log_weight - (x-2*m)**2/2
            require(left == envelope - (b-1)*v - v, "left crossing component")
            require(right == envelope - (b-1)*v + v, "right crossing component")
            require(right-left == 2*v, "crossing separation and sign")
            for slope in [Q(0), Q(1, 17), Q(1, 9)]:
                theta = m*((b+1)/2 + slope)
                log_ratio = ((center-theta)**2 - center**2)/2
                signed_term = log_ratio - (x-theta)**2/2
                require(signed_term == envelope - (b-1)*v/2 + slope*v,
                        "real exponential realized by a Gaussian translate")
                if v:
                    require(log_ratio - (x-theta)**2/2 !=
                            envelope - (b-1)*v + slope*v, "unbalanced envelope control")


def truncation_rectangles():
    for size in range(2, 35):
        length = 1 << (size-1).bit_length()
        pairs = Counter()
        while length >= 2:
            for start in range(0, size, length):
                middle = start + length//2
                for i in range(start, min(middle, size)):
                    for j in range(middle, min(start+length, size)):
                        pairs[i, j] += 1
            length //= 2
        expected = {(i, j): 1 for j in range(size) for i in range(j)}
        require(pairs == expected, "strict triangular decomposition")


def compact_stencils():
    for k in range(2, 17):
        h = Q(1, k**3)
        weights = [(-1)**(k-i) * comb(k, i) / h**k for i in range(k+1)]
        for n in range(k+7):
            moment = sum(w * (i*h)**n for i, w in enumerate(weights))
            if n < k:
                require(moment == 0, "lower Hermite coefficient")
            else:
                ell = n-k
                bound = factorial(n) * (k*h)**ell / factorial(ell)
                require(0 < moment <= bound, "divided difference moment")
                if not ell:
                    require(moment == factorial(k), "first surviving coefficient")
        # Removing the first atom already spoils cancellation in order zero.
        require(sum(weights[1:]) != 0, "one missing translate")


def conditional_gaussian():
    for theta in [Q(-5, 3), Q(0), Q(7, 4)]:
        for x in [Q(-2, 3), Q(4, 5), Q(2)]:
            for u in [Q(-1), Q(1, 3)]:
                observed = (x-theta)**2 + (u-x)**2
                bridge = 2*(x-(theta+u)/2)**2 + (u-theta)**2/2
                require(observed == bridge, "Gaussian side observation")
    # Posterior error after discarding tails is bounded by conditional Jensen.
    for weights in [(2, 4, 3, 1), (7, 1, 1, 2), (1, 2, 7, 5)]:
        theta = (-6, -1, 2, 7)
        mass = sum(weights)
        truth = Q(sum(w*t for w, t in zip(weights, theta)), mass)
        retained = Q(-weights[1] + 2*weights[2], weights[1]+weights[2])
        lost = [(weights[i], theta[i]) for i in (0, 3)]
        conditional_error = sum(w*(t-retained) for w, t in lost) / mass
        require(truth-retained == conditional_error, "discarded posterior mean")
        tail_cost = Q(sum(w*(abs(t)+2)**2 for w, t in lost), mass)
        require((truth-retained)**2 <= tail_cost, "conditional loss bound")


def rare_atoms():
    for p in (1, 2, 4, 6):
        for b in (32, 64, 128):
            eta = Q(1, b**p)
            signal = eta*b*b
            # exp(-b^2/8) <= (1+b^2/(8m))^-m, m=32.
            gaussian_error = (1+Q(b*b, 8*32))**(-32)
            require(gaussian_error < eta/1000, "rare atom recoverability")
            lower = signal-b*b*gaussian_error
            require(Q(999, 1000)*signal < lower <= signal, "leading term")
    for j in range(2, 12):
        h = Q(1, j)
        root = 1-h*h/2
        eta = h*h-h**4/4
        require(root**2 == 1-eta and 2*(1-root) == h*h, "radius calibration")
        require(root**2 != 1-h*h, "uncalibrated spike")


if __name__ == "__main__":
    oscillation()
    crossing_gaussians()
    truncation_rectangles()
    compact_stencils()
    conditional_gaussian()
    rare_atoms()
    print("PASS: packet, crossing components, triangular blocks, compact stencils, Gaussian bridge, rare atoms")
