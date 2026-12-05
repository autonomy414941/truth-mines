"""Exact finite checks for the fiber bound, translation group, and scale estimates."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def check(test, description):
    if not test:
        raise ValueError(description)


def strip_curvature():
    # Parameter u = tan(theta / 2), so cos(theta) = (1-u^2)/(1+u^2).
    for u in (Q(k, 13) for k in range(-12, 13)):
        cosine = (1 - u**2) / (1 + u**2)
        sine = 2 * u / (1 + u**2)
        dtheta_du = 2 / (1 + u**2)
        dcos_du = -4 * u / (1 + u**2)**2
        slope = dcos_du / (2 * cosine * dtheta_du)
        check(slope == -sine / (2 * cosine), "slope of log fiber radius")
        curvature = -(1 + u**2) / ((1 - u**2)**2 * dtheta_du)
        check(curvature == -1 / (2 * cosine**2) < 0, "strict logarithmic concavity")
        check((cosine == 1) == (u == 0), "unique full transverse fiber")
    return 25


def divided_power(z, b, degree):
    if degree < 0:
        return -divided_power(z, b, -degree) / (z*b)**(-degree)
    return sum((z**j * b**(degree-1-j) for j in range(degree)), Q(0))


def lattice_ideal():
    # On functions of E and its inverse the sampling ideal is literal
    # Laurent division. The product formula uses both hyperplane terms.
    count = 0
    for i, j in product(range(-4, 5), repeat=2):
        for x, y, b, c in ((Q(3), Q(2), Q(1), Q(-1)),
                           (Q(1, 2), Q(1, 3), Q(1, 2), Q(3))):
            a = (x-b) * divided_power(x, b, i) * y**j
            d = b**i * (y-c) * divided_power(y, c, j)
            check(x**i * y**j - b**i * c**j == a + d, "coordinate ideal identity")
            count += 1
    check(Q(3)*2 - 1 != (Q(3)-1)*2, "omitting the second coordinate fails")
    return count


def inner(u, v):
    # Coordinates (a,b) denote a+ib. First argument complex linear.
    return (sum(x*s + y*t for (x, y), (s, t) in zip(u, v)),
            sum(y*s - x*t for (x, y), (s, t) in zip(u, v)))


def translate(point, a, t):
    re, im, eta = point
    cross_re, cross_im = inner(eta, a)
    eta_new = tuple((x+s, y+u) for (x, y), (s, u) in zip(eta, a))
    return re + 2*cross_re + inner(a, a)[0], im + 2*cross_im + t, eta_new


def height(point):
    return point[0] - inner(point[2], point[2])[0]


def heisenberg():
    vecs = [((Q(1, 3), Q(2)), (Q(-1), Q(1, 2))),
            ((Q(3), Q(-1)), (Q(1, 5), Q(0)))]
    count = 0
    for a, b, eta in product(vecs, repeat=3):
        point = 1 + inner(eta, eta)[0], Q(4, 7), eta
        shift = translate(point, a, Q(2, 3))
        check(height(shift) == height(point), "Siegel height invariance")
        both = tuple((x+s, y+u) for (x, y), (s, u) in zip(a, b))
        t = Q(2, 3) - Q(1, 2) + 2*inner(a, b)[1]
        check(translate(shift, b, -Q(1, 2)) == translate(point, both, t),
              "Heisenberg central cocycle")
        if a != b:
            check(translate(shift, b, -Q(1, 2)) != translate(point, both, Q(1, 6)),
                  "the noncommuting translations need the cocycle")
        count += 1
    return count


def parabolic_generators():
    count = 0
    for eta, a, b, t in product((Q(-2, 3), Q(0), Q(3, 2)),
                                (Q(-1), Q(0), Q(1, 4)),
                                (Q(-2, 5), Q(1)), (Q(0), Q(2, 7))):
        # Real eta, complex horizontal increment a+ib, real central increment t.
        tau = 1 + eta**2
        den = 1 + tau
        x, v = 2/den, 2*eta/den
        tau_re, tau_im = 2*eta*a, t - 2*eta*b
        dx = (-2*tau_re/den**2, -2*tau_im/den**2)
        dv = (2*(a*den - eta*tau_re)/den**2, 2*(b*den - eta*tau_im)/den**2)
        check(dx == (-x*v*a, x*v*b - t*x**2/2), "normal generator")
        check(dv == (x*a - v**2*a, x*b + v**2*b - t*x*v/2), "transverse generator")
        check(v**2 < 2*x - x**2 <= 2*x, "transverse size inside the ball")
        count += 1
    for root in (Q(1), Q(3, 2), Q(4), Q(17)):
        r = (root**2 - 1)/(root**2 + 1)
        coefficient = 2*root/(root**2 + 1)
        check(coefficient/(1-r) == root, "largest transverse dilation coefficient")
        count += 1
    return count


def prescribed_entry():
    delta, size = Q(1, 2), Q(1)
    epsilon = delta / (2*(delta + size))
    count = 0
    for i in range(17):
        for j in range(17-i):
            for left, right in product((-1, 1), repeat=2):
                q, p = left*Q(i, 16), right*Q(j, 16)
                guard = 1 - q*q - p*p
                check(q*q + p*p <= max(abs(q), abs(p)), "one weight dominates a small guard")
                # Rows with opposing signs and different separated coordinates.
                for f, g in (((delta, 0), (-delta, 0)), ((0, -size), (delta, 0))):
                    blend = max(abs(q*a + p*b) for a, b in zip(f, g))
                    check(max(blend, guard) >= min(delta/2, epsilon), "augmented row stays separated")
                count += 1
    q = p = Q(1, 2)
    check(q - p == 1-q-p == 0 and 1-q*q-p*p == Q(1, 2),
          "the linear guard loses separation when opposite values cancel")
    return count


def scales():
    ratios = [None] + [2 + j//2 for j in range(18)]
    a = [1]
    for ratio in ratios[1:]:
        a.append(a[-1]*ratio)
    count = 0
    for J in range(1, len(a)-1):
        for xi in (Q(1, a[J]), Q(2, a[J] + a[J-1])):
            check(a[J]*xi >= 1 > a[J-1]*xi, "crossing index")
            for j in range(J+1, len(a)):
                ell = j - J
                remaining = prod(1/(a[i]*xi) for i in range(J, j))
                decay = Q(1, 2**(ell*(ell-1)//2))
                check(remaining <= decay, "Gaussian tail in scale index")
                for order in range(1, min(ell, 6)+1):
                    raw = (a[j]*xi)**order * remaining**2
                    check(raw <= ratios[j]**(order**2)*decay, "weighted tail cancellation")
                    count += 1
                derivative_cost = sum(min(1, a[i]*xi) for i in range(1, j+1))
                check(derivative_cost <= ell+3, "Cauchy circle denominator sum")
    # At each midpoint a previous weight is negligible and the new weight
    # approaches one. Keeping a fixed ratio prevents this conclusion.
    for t in (2, 4, 8, 16, 32, 64):
        q = Q(t, t+1)**4
        check(0 < 1-q <= Q(4, t+1), "separated midpoint scales")
    check(Q(2, 3)**4 < Q(1, 2), "a fixed ratio does not isolate the intended slot")
    return count


def main():
    for case in (strip_curvature, lattice_ideal, heisenberg, parabolic_generators, prescribed_entry, scales):
        print(f"{case.__name__}: {case()} exact cases")


if __name__ == "__main__":
    main()
