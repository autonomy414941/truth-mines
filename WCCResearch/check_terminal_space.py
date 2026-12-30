"""Tests for proper-time gap, contact slack and moving terminal pasts."""
from math import acosh, asinh, pi, sqrt
from fractions import Fraction as F
import mpmath as mp


def ordered_gaps():
    # On a finite chronological set, use all nonempty subsets, not just pasts.
    # Distances are directed and can vanish on proper inclusions.
    points = [(0, 0), (1, 1), (1, -1), (2, 0), (4, -1), (5, 0)]
    d = [[max(0, t-s-abs(y-x)) for t, y in points] for s, x in points]
    masks = range(1, 1 << len(points))
    sets = {a: [x for x in range(len(points)) if a >> x & 1] for a in masks}
    clock = {a: [max(d[i][j] for j in sets[a]) for i in range(len(points))]
             for a in masks}
    gap = {(a, b): min(clock[b][i] for i in sets[a]) for a in masks for b in masks}
    count = 0
    for a in masks:
        assert gap[a, a] == 0
        larger = [b for b in masks if a & b == a]
        for b in larger:
            assert gap[a, b] == min(clock[b][i]-clock[a][i] for i in sets[a])
            for c in larger:
                if b & c != b:
                    continue
                assert gap[a, b] + gap[b, c] <= gap[a, c]
                count += 1
    assert any(gap[a, b] == 0 for a in masks for b in masks if a & b == a and a != b)
    assert any(gap[a,b] + gap[b,c] < gap[a,c] for a in masks for b in masks for c in masks
               if a & b == a and b & c == b)
    return count


def envelope():
    count = 0
    # Flat proper time squared from a point to two different vertices.
    # Along the maximizing segment toward the farther target the other
    # distance cannot overtake it. Use rational velocities and proper times.
    for m in range(1, 9):
        for j in range(-10, 11):
            q = F(j, 11)
            gamma, boost = (1+q*q)/(1-q*q), 2*q/(1-q*q)
            assert gamma**2-boost**2 == 1
            for k in range(-8, 9):
                v = F(k, 9)
                a, b = (1+v*v)/(1-v*v), 2*v/(1-v*v)
                l = F(m, 8)
                for i in range(1, 9):
                    r = F(i, 9)
                    dt, dx = a*l-r*gamma, b*l-r*boost
                    u2 = max(0, dt*dt-dx*dx) if dt > 0 else F(0)
                    assert u2 <= (1-r)**2
                    if m < 8 or q != v:
                        assert u2 < (1-r)**2
                    count += 1
    return count


def cap():
    # F(c)/(4*pi) = (c sqrt(c^2-1) - acosh c)/2.
    count = 0
    for k in range(1, 70):
        c = 1+k*k/127
        x = sqrt(c*c-1)
        value = (c*x-acosh(c))/2
        assert value > 0 and value < x**3/3
        inv = (3*value)**(1/3)
        assert c > sqrt(1+inv**2)
        for i in range(1, 25):
            s = 1+i/17
            q = sqrt(s*s-1)
            # Young inequality in the cap rearrangement argument.
            h = s*(s*q-asinh(q))/2-q**3/3
            exact = x**3/3-value
            bound = (s-1)*value-h
            assert bound <= exact + 1e-10*max(1, exact)
            count += 1
    return count


def flat_slack():
    count = 0
    # Exact radial integration of the Minkowski time difference.
    with mp.workdps(60):
        def primitive(t, d):
            angle = mp.asin(d/t)
            return t**4*(angle-mp.sin(4*angle)/4)/8
        for r in (mp.mpf(".025"), mp.mpf(1), mp.mpf(13)):
            for length in (mp.mpf(".02"), mp.mpf("1"), mp.mpf("20")):
                for i in range(1, 19):
                    d = r*mp.mpf(2)**(-i)
                    slack = 3*(primitive(r+length,d)-primitive(r,d))/d**3-length
                    scale = d**2*length/(r*(r+length))
                    bound = (mp.mpf(3)/5)/(1+mp.sqrt(1+(d/r)**2))
                    assert slack/scale > bound
                    if i == 18:
                        assert abs(slack/scale - mp.mpf(".3")) < mp.mpf("1e-10")
                    count += 1
        # Sharp hyperboloid weight at exponent three.
        cap3 = mp.quad(lambda t: mp.sinh(t)**2/mp.cosh(t)**3, [0,1,mp.inf])
        assert abs(4*mp.pi*cap3-mp.pi**2) < mp.mpf("1e-48")
    return count + 1


def singular_schedule():
    count = 0
    # f_s=s+u+one jump. The a.e. derivative misses the singular part,
    # in the direction needed in both Jensen estimates.
    for k in range(1, 11):
        u = F(k, 13)
        for j in range(1, 9):
            jump = F(j, 9)
            for n in range(1, 17):
                at = F(n,17)
                # Mean of f*a with respect to s on [0,1].
                mean = u+F(1,2)+jump*(1-at)
                rhs = ((1+u+jump)**2-u**2)/2
                assert rhs-mean == jump*(at+u+jump/2)
                assert 1/mean**3 > 1/rhs**3
                count += 1
    return count


if __name__ == "__main__":
    checks = [f() for f in [ordered_gaps, envelope, cap, flat_slack, singular_schedule]]
    print("Terminal space cases", checks, "total", sum(checks))
