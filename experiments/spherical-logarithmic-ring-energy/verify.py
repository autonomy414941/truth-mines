"""Exact finite checks for the mass-discrepancy and ring-product identities."""
from fractions import Fraction as Q
from itertools import accumulate, combinations
from math import gcd, lcm

from construct import points, ring_plan


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def multiply(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def power(a, n):
    z = (1, 0)
    for _ in range(n):
        z = multiply(z, a)
    return z


def horizontal_directions(r, base):
    unit = {2: (-1, 0), 4: (0, 1)}[r]
    return [multiply(base, power(unit, j)) for j in range(r)]


def product_direct(sizes, starts):
    """Product of squared chords over unordered pairs, grouping opposite angles."""
    mass = sum(sizes)
    left = 0
    rings = []
    product = Q(1)
    for r, base in zip(sizes, starts):
        z = Q(2*left+r, mass)-1
        dirs = horizontal_directions(r, base)
        for a, b in combinations(dirs, 2):
            product *= (1-z*z)*sum((x-y)**2 for x, y in zip(a, b))
        for w, prev in rings:
            for a in prev:
                for b in dirs[:r//2]:
                    dot = sum(x*y for x, y in zip(a, b))
                    product *= (2-2*w*z)**2-4*(1-w*w)*(1-z*z)*dot**2
        rings.append((z, dirs))
        left += r
    return product


def exp_twice_energy(sizes, starts, cross_multiplier=2):
    """Exponentiate (2) after evaluating the discrepancy integral exactly."""
    n = sum(sizes)
    answer = Q(1, 2**(2*n*n))
    edges = [0, *accumulate(sizes)]
    odds = []
    for i, r in enumerate(sizes):
        lo, hi = edges[i:i+2]
        mid = Q(lo+hi, 2)
        for a, b, f in ((lo, mid, lo), (mid, hi, hi)):
            if f:
                answer *= Q(b, a)**(f*f)
            if f != n:
                answer *= Q(n-a, n-b)**((n-f)**2)
        answer *= (4*mid*(n-mid)/(n*n*r*r))**r
        odds.append(mid/(n-mid))
        for j in range(i):
            g, order = gcd(sizes[j], r), lcm(sizes[j], r)
            relative = multiply(starts[i], (starts[j][0], -starts[j][1]))
            cos_phase = power(relative, order)[0]
            q = (odds[j]/odds[i])**(order//2)
            answer /= (1-2*q*cos_phase+q*q)**(cross_multiplier*g)
    return answer


def check_blocks(n):
    """Read the emitted plan and verify its defining integer inequalities."""
    it = iter(ring_plan(n))
    halves = (n//2, n-n//2)
    for side, mass in enumerate(halves):
        cuts = {mass//(2**i) for i in range(mass.bit_length()+1)}
        edges = sorted(cuts if side == 0 else {n-x for x in cuts})
        for a, b in zip(edges, edges[1:]):
            groups = 1
            while groups**6 < b-a:
                groups += 1
            bounds = [a+(b-a)*j//groups for j in range(groups+1)]
            for lo, hi in zip(bounds, bounds[1:]):
                length = hi-lo
                left = lo
                observed = []
                while left < hi:
                    start, size, offset = next(it)
                    check(start == left and size > 0, "contiguous row mass")
                    observed.append((size, offset))
                    left += size
                check(left == hi, "a row crosses a block boundary")
                k = len(observed)
                mid = Q(lo+hi, 2)
                v = mid*(1-mid/n)
                # 10.88 < 2 pi sqrt(3) < 10.89, also enclosing the dyadic
                # approximation at all the tested sizes.
                if k > 1:
                    check(k*k*Q(1088, 100)*v <= length**2, "too many rows")
                if k < length:
                    check((k+1)**2*Q(1089, 100)*v > length**2, "too few rows")
                r, extra = divmod(length, k)
                expected = [(r, j % 2) for j in range(k-extra)]
                expected.extend((r+1, j % 2) for j in range(extra))
                check(observed == expected, "run populations or stagger phases")
    check(next(it, None) is None, "mass after final hemisphere")


def main():
    start_pool = [(Q(1), Q(0)), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(-12, 13))]
    for sizes in ((2,), (4,), (2, 2), (2, 4), (4, 2), (4, 4), (2, 4, 2), (4, 2, 4, 4)):
        for k in range(3):
            starts = [start_pool[(j+k) % 3] for j in range(len(sizes))]
            result = exp_twice_energy(sizes, starts)
            check(result * product_direct(sizes, starts)**2 == 1,
                  "ordered energy disagrees with product of direct squared chords")
            if len(sizes) > 1:
                check(result != exp_twice_energy(sizes, starts, 1), "lost ordering control")
    for n in (2, 3, 4, 5, 9, 17, 29, 64, 127):
        X = list(points(n))
        check(all(sum(t*t for t in x) == 1 for x in X), "sphere membership")
        check(len(set(X)) == n, "cardinality")
    for n in (6, 31, 95, 512, 1023, 4097, 65539, 10**6):
        check_blocks(n)
    print("PASS: 24 exact energy products, ordering controls, rational coordinates and integer row plans")


if __name__ == "__main__":
    main()
