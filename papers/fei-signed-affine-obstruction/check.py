"""Finite rational checks for the signed-affine approximation obstruction."""
from fractions import Fraction
from itertools import combinations_with_replacement


def require(condition, message):
    if not condition:
        raise ValueError(message)


def product(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def integer_phase(values):
    value = (1, 0)
    for sign in values:
        value = product(value, (3, 4*sign))
    return value


def covariance(free, dependent):
    span = {0}
    for row in dependent:
        span |= {row ^ x for x in span}
    bound = (1+Fraction(16, 25)) ** (len(span).bit_length()-1)-1
    m = 1 << free
    fourier_mass = sum(Fraction(16, 25)**u.bit_count()
                       * Fraction(9, 25)**(free-u.bit_count())
                       for u in span if u)
    require(fourier_mass <= bound, "information-coordinate bound")
    sum_f, sum_b, sum_joint = [0, 0], [0, 0], [0, 0]
    for x in range(m):
        f = integer_phase([(-1)**((x >> i) & 1) for i in range(free)])
        b = integer_phase([(-1)**((x & u).bit_count() & 1) for u in dependent])
        a = product(f, b)
        for j in range(2):
            sum_f[j] += f[j]
            sum_b[j] += b[j]
            sum_joint[j] += a[j]
    prod = product(sum_f, sum_b)
    cov2 = Fraction(sum((m*sum_joint[j]-prod[j])**2 for j in range(2)),
                    (m*m*5**(free+len(dependent)))**2)
    require(cov2 <= fourier_mass, "covariance Cauchy--Schwarz")


def exchange(payload, ell, core):
    mask = (1 << core)-1
    rows = 1 << (payload+ell+core)
    selector = 1
    majority = {x for x in range(1 << payload) if 2*x.bit_count()>payload}
    gate_mask = (1 << ell)-1
    A = {x for x in range(rows) if x & mask ==
         (selector if ((x >> core) & gate_mask == 0
                       and x >> (core+ell) in majority) else 0)}
    C = {x for x in range(rows) if x & mask == 0}
    boundary = sum((x ^ (1 << j)) not in A for x in A
                   for j in range(payload+ell+core))
    maj_boundary = sum((x ^ (1 << j)) not in majority for x in majority
                       for j in range(payload))
    require(len(A) == len(C), "same density")
    require(Fraction(len(A ^ C), len(C)) == Fraction(1, 1 << ell),
            "relative difference")
    require(Fraction(boundary, len(A))-core ==
            Fraction(ell + Fraction(2*maj_boundary, 1 << payload), 1 << ell),
            "edge defect")


def main():
    count = 0
    for free in [2, 3, 4]:
        for d in [1, 2]:
            for dep in combinations_with_replacement(range(1 << free), d):
                covariance(free, dep)
                count += 1
    for payload in [1, 3, 5]:
        for ell in [1, 2, 3]:
            for core in [1, 2, 3]:
                exchange(payload, ell, core)
    print(f"Verified {count} rational covariance cases and 27 exchange cases.")


if __name__ == "__main__":
    main()

