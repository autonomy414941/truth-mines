"""Exact Gaussian and spherical replica coefficients for a common sparse support."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def gaussian_moment(order):
    if order % 2:
        return 0
    return prod(range(1, order, 2))


def sphere_denominator(rows, degree):
    return prod(rows + 2 * i for i in range(degree))


def sign_moment(h, degree):
    return Fraction(sum(comb(h, j) * (2*j-h)**(2*degree) for j in range(h+1)), 2**h)


def replica_coefficient(rows, k, h, degree, spherical):
    # Coefficient of beta^(2 degree) for two independent latent factors.
    denominator = sphere_denominator(rows, degree)
    dot_moment = gaussian_moment(2*degree) * denominator
    if spherical:
        dot_moment *= Fraction(rows**(2*degree), denominator**2)
    return Fraction(dot_moment * sign_moment(h, degree), factorial(2*degree) * k**(2*degree))


def expand_shifted_means(rows, k, h, degree, spherical):
    # Expand the Frobenius inner product of the two Gaussian means entry by entry.
    order = 2 * degree
    total = 0
    for entries in product(range(rows*h), repeat=order):
        column_parity = 0
        row_orders = [0] * rows
        for entry in entries:
            row, column = divmod(entry, h)
            row_orders[row] += 1
            column_parity ^= 1 << column
        if column_parity == 0:
            total += prod(gaussian_moment(count)**2 for count in row_orders)
    result = Fraction(total, factorial(order) * k**order)
    if spherical:
        result *= Fraction(rows**order, sphere_denominator(rows, degree)**2)
    return result


def multiply_truncated(left, right):
    return [sum(left[i] * right[j-i] for i in range(j+1)) for j in range(len(left))]


def check_coefficients():
    k = 3
    for rows, h, degree in product((1, 2), range(k+1), range(4)):
        for spherical in (False, True):
            explicit = expand_shifted_means(rows, k, h, degree, spherical)
            formula = replica_coefficient(rows, k, h, degree, spherical)
            require(explicit == formula, "mean-shift expansion disagrees with overlap kernel")
        # Spherical angular bound, then the Gaussian bound for the fair-sign sum.
        angular = Fraction(gaussian_moment(2*degree) * rows**degree * sign_moment(h, degree),
                           factorial(2*degree) * k**(2*degree))
        gaussian = Fraction(comb(2*degree, degree) * (rows*h)**degree,
                            (4*k*k)**degree)
        require(formula <= angular <= gaussian, "coefficient domination failed")


def check_overlap_mixing():
    d, k, rows, order = 6, 3, 2, 3
    supports = [set(subset) for subset in combinations(range(d), k)]
    hist = [0] * (k+1)
    for a, b in product(supports, repeat=2):
        hist[len(a & b)] += 1
    weights = [Fraction(count, len(supports)**2) for count in hist]
    for h in range(k+1):
        missing = k-h
        shell = comb(k, missing)*comb(d-k, missing)
        require(hist[h] == len(supports)*shell, "support overlap shell for side information")
    for j in range(k+1):
        moment = sum(weights[h] * comb(h, j) for h in range(j, k+1))
        require(moment == Fraction(comb(k, j)**2, comb(d, j)), "overlap factorial moment")
        require(moment <= comb(k, j) * Fraction(k, d)**j, "sampling bound")

    one = [[replica_coefficient(rows, k, h, j, True) for j in range(order+1)]
           for h in range(k+1)]
    two = [multiply_truncated(poly, poly) for poly in one]
    shared = [sum(w * poly[j] for w, poly in zip(weights, two)) for j in range(order+1)]
    avg = [sum(w * poly[j] for w, poly in zip(weights, one)) for j in range(order+1)]
    resampled = multiply_truncated(avg, avg)
    require(shared[1] == resampled[1] and shared[2] > resampled[2],
            "independent-support negative control failed to distinguish two batches")

    # Independent check: enumerate the relative signs themselves for both replicas' products.
    unit = [replica_coefficient(rows, k, 1, j, True) for j in range(order+1)]
    direct = [Fraction(0) for _ in unit]
    locked = [Fraction(0) for _ in unit]
    for h, weight in enumerate(weights):
        signs = list(product((-1, 1), repeat=h))
        polynomials = [[c * sum(word)**(2*j) for j, c in enumerate(unit)] for word in signs]
        for p in polynomials:
            for j, coefficient in enumerate(multiply_truncated(p, p)):
                locked[j] += weight * coefficient / len(signs)
            for q in polynomials:
                for j, coefficient in enumerate(multiply_truncated(p, q)):
                    direct[j] += weight * coefficient / len(signs)**2
    require(shared == direct, "shared-support independent-sign law")
    require(locked[2] > shared[2], "locked-sign negative control was accepted")


def check_held_out_regression():
    k = 4
    beta = Fraction(5, 3)
    for pattern in product((-1, 0, 1), repeat=3):
        active = sum(x*x for x in pattern)
        a = beta*active/k
        for target in (-1, 1):
            cross = [beta*target*x/k for x in pattern]
            weights = [entry/(1+a) for entry in cross]
            projected = sum(x*w for x, w in zip(pattern, weights))
            for i, x in enumerate(pattern):
                require(weights[i]+beta*x*projected/k == cross[i], "regression normal equations")
            explained = sum(c*w for c, w in zip(cross, weights))
            require(1+beta/k-explained == 1+beta/(k*(1+a)), "held-out residual variance")
            require(explained == beta*a/(k*(1+a)), "held-out standardized mean coefficient")


def check_critical_bounds():
    for a, y in product((Fraction(-1, 3), Fraction(0), Fraction(1, 5)),
                        (Fraction(0), Fraction(1, 5), Fraction(3, 5), Fraction(1))):
        excess = a*y/2-y*y/12
        require(excess <= Fraction(3, 4)*max(a, 0)**2, "quartic Chernoff envelope")
    for root, a in product((Fraction(1, 2), Fraction(1), Fraction(2)),
                           (Fraction(1, 4), Fraction(1), Fraction(3))):
        edge = (1+root)**2
        branch = (1+a)*(1+root**2/a)
        require(branch-edge == (a-root)**2/a, "spiked eigenvalue gap identity")
    # Extending the outlier expression to a subcritical spike spuriously detaches.
    require((1+Fraction(1, 4))*(1+1/Fraction(1, 4)) > 4, "subcritical branch control")


if __name__ == "__main__":
    check_coefficients()
    check_overlap_mixing()
    check_critical_bounds()
    check_held_out_regression()
    print("PASS: exact replica coefficients, support and sign couplings, critical bounds and negative controls")
