"""Certify the rational inequalities used below the quartic input scale."""

from fractions import Fraction as F
from itertools import accumulate
from math import comb


class CertificateFailure(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise CertificateFailure(message)


def certify(epsilon, w, bounds):
    lower_eta = 1 - epsilon
    upper_eta = F(3001, 3000)
    lower_b = 4 - 2 * upper_eta
    upper_b = 4 - 2 * lower_eta
    m = 3 * w
    u = (upper_eta - m) / 4
    v = (upper_b - m) / 4
    require(0 < m < min(lower_eta, lower_b, 1), "cell endpoints")
    require(F(3, 20) <= v / u <= 5, "shift domain")
    require(2 * lower_eta > 1, "one input per root class")

    # Quartic Hilbert polynomial 4! R(A,B), evaluated at (1,t).
    t = F(1, 2)
    monomials = [comb(4, j) * comb(2, j - 1) * 2 ** (j - 1) * t**j
                 for j in range(1, 4)]
    hilbert = sum(monomials)
    deriv_a = sum((4 - j) * term for j, term in enumerate(monomials, 1)) / 4
    deriv_b = sum(j * term for j, term in enumerate(monomials, 1)) / (4 * t)
    degree_weight = upper_eta + t * upper_b
    require(hilbert * w**3 > (F(5, 16) * degree_weight)**4, "first cut")
    require(min(deriv_a, deriv_b) * w**2 > (degree_weight / 3)**3, "second cut")

    fourth, third, second, first = bounds
    for dim, threshold, weight in [(4, fourth, u + v), (3, third, v),
                                   (2, second, min(3 * u, 2 * v, u + v))]:
        require(threshold > 0 and
                threshold**dim * (2 * u + v)**(dim - 1) * weight >= (u * v)**dim,
                f"dimension {dim} threshold")
    require(3 * second**2 >= u**2, "surface threshold")
    require(first >= max(u / 2, min(u, v / 4)), "curve threshold")
    tau = F(1, 50000)
    margins = (1 - m - sum(accumulate(bounds, max)) - 4 * tau,
               1 - m - 2 * u - 2 * tau)
    require(min(margins) > 0, "lattice saving")
    return margins


def main():
    epsilon = F(1, 10**6)
    w = F(24809, 100000)
    bounds = (F(4729, 100000), F(5097, 100000), F(6899, 100000), F(76819, 1200000))
    margins = certify(epsilon, w, bounds)
    require(margins == (F(1941, 100000), F(15319, 120000)), "reported margins")
    mutations = [(F(1, 4), w, bounds, "shift domain"),
                 (epsilon, w - F(1, 1000), bounds, "first cut"),
                 (epsilon, w, (bounds[0] / 2, *bounds[1:]), "dimension 4 threshold"),
                 (epsilon, w, (*bounds[:2], F(1, 5), bounds[3]), "lattice saving")]
    for eps, weight, altered, reason in mutations:
        try:
            certify(eps, weight, altered)
        except CertificateFailure as exc:
            require(str(exc) == reason, f"unexpected rejection: {exc}")
        else:
            raise CertificateFailure(f"mutation escaped: {reason}")
    print(f"PASS: determinant cuts, thresholds, margins {margins[0]} and {margins[1]}; "
          f"{len(mutations)} rejected alterations")


if __name__ == "__main__":
    main()
