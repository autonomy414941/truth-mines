"""Scalar and model checks for curvature growth and the past threshold.

No vacuum PDE or maximality statement is decided by these calculations.
"""
from fractions import Fraction as Q
from math import exp, log, log1p, sqrt, isclose
from random import Random


def interpolation():
    # At radius r the pointwise majorant in (12) is r*D+q/r.
    # Minimize over available radii. In the large-radius case one
    # keeps one actual Z factor on the right.
    count = 0
    for i in range(0, 25):
        for j in range(1, 26):
            length, q = Q(j, 8), Q(i, 24)*Q(8, j)
            assert q*length <= 1
            for k in range(1, 65):
                r = Q(k, 32)*length
                D = q/r**2
                trial = min(length, r)
                bound = trial*D+q/trial
                if D >= q/length**2:
                    assert bound**2 <= 4*q*D
                else:
                    assert bound <= 2*q/length
                count += 1
    return count


def band_test():
    # Work in integer time steps, increasing to the future. Each band
    # has width one, divided into subbands of width kappa/2.
    rng = Random(5124)
    count = 0
    for n in (139, 729, 3125, 12289):
        for m in (2, 4, 17, 41):
            steps = [rng.choice((0, 0, 0, 1, 7, 127, 4000)) for _ in range(n)]
            scale = 6400
            cost = [0]
            for x in steps:
                cost.append(cost[-1]+x)
            parts = 2*m
            bad = {}
            for i in range(n):
                level = cost[i]//scale
                delay = 1 + 35//(1+level)
                pos = i+delay
                if (pos >= n or steps[i]*m*delay > scale or
                        (cost[pos]-cost[i])*m > scale):
                    bad[level] = bad.get(level, 0)+1
                count += 1
            for level, items in bad.items():
                delay = 1 + 35//(1+level)
                # Endpoint rounding for the high density test can cost
                # one more step if a jump skips several bands at once.
                assert items <= (1+parts+m)*delay+1
                count += 1
    return count


def exponent_test():
    count = 0
    for C in range(1, 19):
        k = 2*C+6
        for mu in (4, 100, 10**4, 10**8):
            for band in range(120):
                # Logs of d_m, lambda_min, maximal normalized error
                # and the exact envelope (18) after geometry constants.
                x = -log(mu)-k*band+(band+1)/2
                y = -log(mu)-k*(band+1)
                z = C*(band+1)-y/2
                envelope = -log(mu)/2 + (C+k/2+.5) - 2.5*band
                assert isclose(x+z, envelope, abs_tol=1.e-10)
                count += 1
    return count


def records():
    # For each starting time restrict to a finite horizon, then take
    # zero derivative forever. Endpoints of linear pieces suffice.
    rng = Random(9836)
    count = 0
    for _ in range(9):
        times = [0]
        accum = [0]
        for i in range(250):
            times.append(times[-1]+rng.randint(1, 100))
            accum.append(accum[-1]+rng.choice((0, 1, 1, 8, 65)))
        eta = Q(1, 2)
        # Twice the excess to keep the largest comparisons integral.
        arr = [2*a-u for u, a in zip(times, accum)]
        high = len(arr)-1
        for start in range(len(arr)-1, -1, -1):
            if arr[start] >= arr[high]:
                high = start
            for i in range(high, len(arr)):
                assert 2*(accum[i]-accum[high]) <= times[i]-times[high]
                count += 1
        assert eta == Q(1, 2)
    return count


def log1pexp(x):
    return x + log1p(exp(-x)) if x >= 0 else log1p(exp(x))


def kasner():
    count = 0
    # Peak 16 is compatible with a unit integral and support width 1/4.
    completed = 0.
    for j in range(1, 10):
        m = 2**(2**j)
        pulse = 4*log1pexp(m-j*log(2)+log(16))
        before_ratio = (completed+4*j*log(2)/3)/m
        after_ratio = pulse/(m+log(2))
        if j >= 6:
            assert before_ratio < 1.e-7 and after_ratio > 3.9999999
        completed += pulse
        count += 1
    for i in range(1, 1001):
        power = Q(i, 500)
        coefficient = max(2*abs(power-1), 4*power/3)
        assert coefficient >= Q(4, 5)
        assert (coefficient == Q(4, 5)) == (power == Q(3, 5))
        count += 1
    return count


def radial():
    # Homogeneous diagonal metrics h_ii(s)=s^(2*p_i), base a=1.
    # Use the exact conserved null momenta on 3D anisotropic profiles.
    # These small exponents test the optical estimate only.
    rng = Random(32579)
    count = 0
    for _ in range(90):
        powers = [rng.uniform(-.007, .007) for _ in range(3)]
        p = [rng.gauss(0., 1.) for _ in range(3)]
        length = sqrt(sum(y*y for y in p))
        p = [y/length for y in p]
        pos = [0., 0., 0.]
        past = 1.
        for i in range(1, 121):
            s = exp(-i/6)
            u = sqrt(s*past)
            v = [y*u**(-2*k) for k, y in zip(powers, p)]
            e = sqrt(sum(x*y for x, y in zip(v, p)))
            for j in range(3):
                pos[j] += (past-s)*v[j]/e
            if s < .5:
                assert sum(x*y for x, y in zip(pos, p)) > .25
                assert sqrt(sum((x-(1-s)*y)**2 for x, y in zip(pos, p))) < .1
                count += 1
            past = s
    return count


if __name__ == "__main__":
    vals = [f() for f in (interpolation, band_test, exponent_test,
                          records, kasner, radial)]
    print("Past growth cases", vals, "total", sum(vals))
