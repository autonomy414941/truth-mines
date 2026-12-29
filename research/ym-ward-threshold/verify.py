#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent finite checks for the stress-threshold research note.

Run with Python 3 and mpmath. No data files, network, Lean, or random inputs
are needed. The numerical tests are regression tests, not proofs about an
infinite volume or a continuum gauge theory. All checks also run under -O.
"""

from fractions import Fraction as Q
import json
from math import comb, cos, cosh, fsum, hypot, pi, sinh, sqrt
import mpmath as mp


def require(ok, why):
    if not ok:
        raise AssertionError(why)


def nstr(x):
    return mp.nstr(x, 10)


def chebyshev():
    """Build the sampling masks directly over Q, independent of Lean."""
    a = Q(5, 4)  # cosh(log 2)
    prev = {0: Q(1)}
    curr = {-1: a / 2, 1: a / 2}
    tests = 0
    signs = 0
    for n in range(1, 57):
        total = Q(2**n, 2) + Q(1, 2**(n + 1))
        require(sum(curr.values()) == total, "incorrect Chebyshev gain")
        require(max(map(abs, curr)) == n, "time support")
        require(all(v == curr[-k] and v > 0 for k, v in curr.items()), "symmetry")
        for x in (Q(0), Q(1, 2), Q(4, 5), Q(-3, 5), Q(-4, 5)):
            # cos(j theta), cos(theta) = x
            samples = [Q(1), x]
            for _ in range(1, n):
                samples.append(2 * x * samples[-1] - samples[-2])
            y = sum(v * samples[abs(k)] for k, v in curr.items())
            require(abs(y) <= 1, "stop-band amplification")
            signs += int(y < 0)
            tests += 1
        prev, curr = curr, {
            j: a * (curr.get(j-1, 0) + curr.get(j+1, 0)) - prev.get(j, 0)
            for j in range(-n-1, n+2, 2)
        }
    # At finitely many commensurable times a high-frequency atom can mimic DC.
    n = 32
    aliased = [cos((2*pi*n) * j/n) for j in range(-n, n+1)]
    require(min(aliased) > 1-1e-13 and cos((2*pi*n)/(2*n)) < -0.99999, "alias foil")
    # Finite total losses need not leave any positive residual gap.
    for n in range(1, 100):
        require(sum(Q(1, 2**(j+1)) for j in range(n)) + Q(1, 2**n) == 1, "telescoping")
    return dict(exact_band_checks=tests, negative_responses=signs, alias_at_half_step=-1)


def extremal_atoms():
    """No PDE solver. Direct Fourier sums with an explicit analytic tail."""
    k = 24000
    rows = []
    for p in (0.2, 1.0, 2.5, 4.0):
        freqs = [hypot(p, pi*j) for j in range(k+1)]
        weights = [sinh(p)/p] + [
            2 * (-1)**j * p * sinh(p) / freqs[j]**2 for j in range(1, k+1)]
        bound = 2*p*sinh(p)/(pi*pi*k)
        variation = fsum(map(abs, weights))
        require(-1e-12 <= cosh(p)-variation <= bound+1e-12, "TV tail")
        def value(t):
            return fsum(v*cos(w*t) for v, w in zip(weights, freqs))
        err = max(abs(value(t)-1) for t in (0, 0.15, 0.71, 0.91, 0.99, 1))
        require(err <= bound + 1e-11, "constant interval")
        require(abs(value(1.25)-1) > 8*bound, "test must fail outside the interval")
        rows.append(dict(p=p, max_error=err, tail_upper_bound=bound, outside=value(1.25)))
    return rows


def euclidean_density(s, t):
    """(4 pi^2)^2 C_s(t), by radial Bessel differentiation and its ODE."""
    s, t = mp.mpf(s), mp.mpf(t)
    if s == 0:
        return 12/t**8
    z = mp.sqrt(s)*t
    d = z*mp.besselk(1, z)/t**2
    neg_d1_over_t = z**2*mp.besselk(2, z)/t**4
    d2 = s*d + 3*neg_d1_over_t
    return d2 * neg_d1_over_t


def free_scalar():
    """Compare position-space differentiation with positive shell integrals."""
    with mp.workdps(45):
        err = mp.mpf(0)
        for s, t in ((0, 1), (1, 1), (3, 2), (4, mp.mpf("0.4"))):
            e = lambda p: mp.sqrt(s+p*p)
            a = mp.quad(lambda p: p*p*e(p)*mp.exp(-t*e(p)), [0, 1, mp.inf])
            b = mp.quad(lambda p: p**4/(3*e(p))*mp.exp(-t*e(p)), [0, 1, mp.inf])
            err = max(err, abs(a*b/euclidean_density(s, t)-1))
        require(err < mp.mpf("1e-37"), "free positive shell")
        slopes = [mp.log(euclidean_density(1, t)/euclidean_density(1, t+1))
                  for t in (7, 30, 100, 1000)]
        require(all(x > y for x, y in zip(slopes, slopes[1:])) and
                2 < slopes[-1] < mp.mpf("2.006"), "two-particle edge")
        # Opposite momenta are blind. Parallel momenta approach threshold.
        for j in range(1, 30):
            p = Q(1, 2**j)
            require(p + (-p) == 0 and 2*p > 0 and 4*(1+p*p) > 4, "pair amplitude")
        return dict(max_relative_error=nstr(err), effective_energies=list(map(nstr, slopes)))


def jost_checks():
    """Test complex boost, tube orientation and separation with nonzero transverse data."""
    with mp.workdps(55):
        def boost(x, z):
            a, b, c, d = x
            return (a*mp.cosh(z)+b*mp.sinh(z), b*mp.cosh(z)+a*mp.sinh(z), c, d)
        def dot(x, y):
            return x[0]*y[0]-sum(x[i]*y[i] for i in range(1, 4))
        def sub(x, y):
            return tuple(a-b for a, b in zip(x, y))
        def reflect(x):
            return (-x[0], -x[1], x[2], x[3])
        def flip(v):
            return tuple(map(mp.conj, v))
        pts = [(1, 2, 4, -3), (-1, 6, 0, 2), (2, 11, 1, 5)]
        D = mp.j*mp.pi/2
        right = [boost(x, D) for x in pts]
        for x, z in zip(pts, right):
            require(mp.norm(sub(boost(reflect(x), D), flip(z))) < mp.mpf("1e-45"), "reflection")
        shifts = 0
        for n in (1, 3, 17, 300):
            a, s = 20, 1
            r = 2*a+2*s+4
            R = 2*n+r
            require(R-(n+s+a+2) > n+s+a, "causal separation")
            both = [reflect(x) for x in reversed(pts)] + [
                (t, x+R, y, z) for t, x, y, z in pts]
            for x, y in zip(both, both[1:]):
                d = sub(y, x)
                require(d[1] > abs(d[0]), "strict wedge")
                for k in range(1, 17):
                    z = boost(d, D*k/16)
                    iz = tuple(map(mp.im, z))
                    require(iz[0] > 0 and dot(iz, iz) > 0, "complex boost left the forward tube")
                    require(abs(dot(z, z)-dot(d, d)) < mp.mpf("1e-44"), "invariant square")
                    shifts += 1
        return dict(increment_checks=shifts, probe_length=len(pts))


def finite_readings():
    """A positive finite massive list and a massless list with two matched readings."""
    with mp.workdps(72):
        eps = mp.mpf("0.00002")
        def reading(a, b, t):
            return (euclidean_density(0, t)-euclidean_density(eps, t)
                    + euclidean_density(a, t)-euclidean_density(1, t)
                    + euclidean_density(b, t)-euclidean_density(4, t))
        a, b = mp.findroot(lambda a, b: (reading(a, b, 1), reading(a, b, 2)),
                           (1, 4), tol=mp.mpf("1e-60"))
        matched = max(abs(reading(a, b, t)) for t in (1, 2))
        different = abs(reading(a, b, 4))
        require(min(a, b) > eps and matched < mp.mpf("1e-55") and
                different > mp.mpf("1e-11"), "finite-reading distinction")
        return dict(masses_squared_plus=["0", nstr(a), nstr(b)],
                    masses_squared_minus=[nstr(eps), "1", "4"],
                    matched_residual=nstr(matched), unmatched_4=nstr(different))



def moment_indices(n):
    return [(j, k) for j in range(1, n+1) for k in range(j+1)]


def determinant(matrix):
    """Exact rational elimination, no use of the confluent formula."""
    a = [list(row) for row in matrix]
    acc = Q(1)
    for i in range(len(a)):
        piv = next((r for r in range(i, len(a)) if a[r][i]), None)
        if piv is None:
            return Q(0)
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
            acc *= -1
        acc *= a[i][i]
        for r in range(i+1, len(a)):
            rat = a[r][i]/a[i][i]
            for c in range(i, len(a)):
                a[r][c] -= rat*a[i][c]
    return acc


def determinant_test():
    """Rational identity with h and exponential bases varied independently."""
    from math import factorial
    for n in range(1, 6):
        rows = moment_indices(n)
        d = len(rows)
        for h, base in ((Q(1, 7), Q(9, 8)), (Q(3, 5), Q(5, 4))):
            z = {j: base**(j-1) for j in range(1, n+1)}
            def entry(j, k, i):
                return z[j]**i * (j*(i*h)**k + (k*(i*h)**(k-1) if k else 0))
            jac = [[entry(j, k, i) for i in range(1, d+1)] for j, k in rows]
            expected = Q(1)
            for j in z:
                m = j+1
                expected *= j**m*h**(m*(m-1)//2)*z[j]**(m*(m+1)//2)
                for k in range(m):
                    expected *= factorial(k)
                for l in range(1, j):
                    expected *= (z[j]-z[l])**((l+1)*m)
            require(determinant(jac) == expected > 0, "confluent determinant")
            for r in jac:
                r[1] = r[0]
            require(determinant(jac) == 0, "coincident nodes must fail")
    return dict(rational_determinants=10, largest_matrix=d, repeated_node_foils=10)


def certified_scales(nmax=20):
    """Integer ceilings certify a contraction at each stage for a 0/1 seed.

    Only binary logarithms of mass scales are stored. The proof in the note
    also handles finite reading constraints by an inverse chart.
    """
    from math import factorial
    def cl(x):
        return (x-1).bit_length()
    sizes, count, prev = [], 1, 0
    for n in range(1, nmax+1):
        d = len(moment_indices(n))
        a = factorial(d)*(n*2**n)**(d-1)*(2*(d+1))**(d*(d-1)//2)
        b = 8*n*n*2**n
        # For k=log2 L, the ball has radius 2^(-(2n-1)k/2).
        def test(k):
            return (k % 2 == 0 and k >= n*n and k > prev+1 and
                    cl(4*(d+1)) <= (2*n-1)*k//2 and
                    cl(2*a*d*b) <= (2*n-1)*k//2 and
                    cl(4*a*count)+n*(1+prev+cl(k)) <= k//2)
        k = 2
        while not test(k):
            k *= 2
        require(test(k) and not test(k//2), "scale selection")
        # Independent check on the full integer product.
        require(cl(4*a*count*k**n)+n*(1+prev) <= k//2, "target size")
        count += d
        sizes.append(k)
        prev = k
    return dict(stages=nmax, species_each=count, log2_scales=sizes)


def first_stage():
    """Solve the first correction nonlinearly, compare all canceled moments."""
    with mp.workdps(95):
        L = mp.mpf(2)**32
        x, y = mp.root(2, 3), mp.root(4, 3)
        def f(z):
            return z*mp.log(z)
        a, b = mp.findroot(lambda a, b: (a+b-x-y-1/L, f(a)+f(b)-f(x)-f(y)+mp.log(L)/L),
                           (x, y), tol=mp.mpf("1e-85"))
        diffs = [L*a+L*b-L*x-L*y-1, f(L*a)+f(L*b)-f(L*x)-f(L*y)]
        require(max(map(abs, diffs)) < mp.mpf("1e-73"), "degree one")
        require(1 < a < b < 2 and max(abs(a-x), abs(b-y)) < 1/mp.sqrt(L), "tiny shift")
        require(abs(a*a+b*b-x*x-y*y-1/L**2) > mp.mpf("1e-10"),
                "degree one alone need not cancel degree two")
        return dict(shifts=[nstr(a-x), nstr(b-y)], max_error=nstr(max(map(abs, diffs))))


def mellin_zeros():
    """q=2. Double zeros are needed for the log as well as the power."""
    coeff = [Q(1)]
    single = [Q(1)]
    def times(p, b):
        return [x-b*y for x, y in zip(p+[0], [0]+p)]
    for j in range(16):
        single = times(single, Q(1, 2**j))
        coeff = times(times(coeff, Q(1, 2**j)), Q(1, 2**j))
    def sums(v, z):
        return (sum(a*z**k for k, a in enumerate(v)),
                sum(k*a*z**k for k, a in enumerate(v)))
    for j in range(16):
        require(sums(coeff, 2**j) == (0, 0), "power-log annihilation")
        s1, s2 = sums(single, 2**j)
        require(s1 == 0 and s2 != 0, "simple zeros fail")
    h = sums(coeff, Q(1, 2))[0]
    require(Q(8, 100) < h < Q(9, 100), "positive seed")
    # Seed g=1_(0,1). For 2^(i-1) < s < 2^i the signed density is a tail.
    tails = [sum(a*Q(1, 2**k) for k, a in enumerate(coeff) if k >= i)
             for i in range(len(coeff)+1)]
    require(min(tails) < 0 and all(1+v/2 > 0 for v in tails[1:]), "positive perturbation")
    return dict(exact_double_zeros=16, simple_zero_foils=16,
                near_zero=float(h), min_signed_tail=float(min(tails)))


def spin_projector():
    """Check signs, conservation, trace and positivity via explicit real Gram factors."""
    mat = (1, -1, -1, -1)
    idx = range(4)
    def metric(i, j):
        return mat[i] if i == j else 0
    for (E, x, y, z) in ((Q(2), 0, 0, 0), (Q(5), Q(3), 0, 0),
                         (Q(5), Q(1), Q(2), Q(2)), (Q(9), Q(2), Q(5), Q(3))):
        p = (E, -x, -y, -z)
        s = E**2-x*x-y*y-z*z
        require(s > 0, "timelike")
        def P(i, j):
            return p[i]*p[j]-s*metric(i, j)
        def Pi(i, j, k, l):
            return (P(i,k)*P(j,l)+P(i,l)*P(j,k))/2-P(i,j)*P(k,l)/3
        # Exact projector identity. Inner products of the spatially projected
        # tensor features are positive in the rest frame. Here P has a direct
        # weighted Gram decomposition using the spatial components and s.
        def inner(i, j):
            # Features x_a (a=1,2,3) form a basis with Gram s I + p p^T,
            # feature 0 is -sum p^a x_a/E by transversality.
            v = [p[k]/E if i == 0 else Q(i == k) for k in range(1, 4)]
            w = [p[k]/E if j == 0 else Q(j == k) for k in range(1, 4)]
            return (s*sum(a*b for a, b in zip(v,w)) +
                    sum(a*b for a,b in zip(v,p[1:]))*sum(a*b for a,b in zip(w,p[1:])))
        require(all(inner(i,j) == P(i,j) for i in idx for j in idx), "positive Gram")
        for k in idx:
            for l in idx:
                require(sum(mat[i]*Pi(i,i,k,l) for i in idx) == 0, "trace")
                for j in idx:
                    require(sum(mat[i]*p[i]*Pi(i,j,k,l) for i in idx) == 0, "divergence")
                    for i in idx:
                        t = sum(mat[a]*mat[b]*Pi(i,j,a,b)*Pi(a,b,k,l) for a in idx for b in idx)
                        require(t == s*s*Pi(i,j,k,l), "spin two projection")
        require((Pi(0,1,0,1) > 0) == (E*E > s), "rest-frame node")
    return dict(exact_projector_entries=4**5, timelike_momenta=4)


def main():
    checks = [chebyshev, extremal_atoms, jost_checks, free_scalar, finite_readings,
              determinant_test, certified_scales, first_stage, mellin_zeros, spin_projector]
    print(json.dumps({check.__name__: check() for check in checks}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
