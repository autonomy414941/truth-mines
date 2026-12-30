"""Exact bounds for the adaptive deletion and the SU(2) character rectangles.

Uses only Python's standard library. All decisions use rational arithmetic.
The two earlier ordinary-moment bounds are inputs. See AdaptiveStrip.md.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial


def need(ok):
    if not ok:
        raise ArithmeticError("rational certificate failed")


def atan_bounds(t, n=20):
    need(0 < t < 1 and n % 2 == 0)
    x = sum((-1)**j * t**(2*j+1) / (2*j+1) for j in range(n))
    return x, x + t**(2*n+1) / (2*n+1)


def exp_hi(t, n=16):
    need(0 <= t <= 1 and n >= 2)
    return sum(t**k/factorial(k) for k in range(n)) + 2*t**n/factorial(n)


def exp_lo(t, n=16):
    need(t >= 0)
    return sum(t**k/factorial(k) for k in range(n))


def log1m_hi(t, n=10):
    need(0 <= t < 1)
    return sum(t**k/k for k in range(1, n)) + t**n/(n*(1-t))


def cmul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


b = Q('1.070')
y0 = Q('1.04884')
c = Q('.015985')
i2 = Q('.020069')
a = Q('.94')
d = Q('.99816')
s = Q('1.0063')
mu = Q('1.0079')
t = i2/c
A = 3*(1+2*t)/(3+t)
B = 3*t/(3+t)


@lru_cache(None)
def normalized_sq(k, x, y, n=11):
    # |k! (2/z)^k I_k(z)|^2. Keep degrees through (z^2)^n.
    z = (x, y)
    need(k >= 1 and x*x+y*y <= b*b)
    v = cmul(z, z)
    w = (Q(1), Q(0))
    r, j = w
    term = Q(1)
    for h in range(1, n+1):
        den = 4*h*(k+h)
        q, l = cmul(w, v)
        w = (q/den, l/den)
        r += w[0]
        j += w[1]
        term *= (x*x+y*y)/den
    err = 2*term*(x*x+y*y)/(4*(n+1)*(k+n+1))
    # Both moduli below 2 by the absolute series.
    center = r*r+j*j
    need(center > 4*err)
    return center-4*err, center+4*err


def ratio_sq(x, y, k):
    # Bounds for |u_k(x+i y)/u_k(b)|^2
    l1, u1 = normalized_sq(1, b, Q(0))
    l2, u2 = normalized_sq(k+1, b, Q(0))
    l3, u3 = normalized_sq(1, x, y)
    l4, u4 = normalized_sq(k+1, x, y)
    t2 = ((x*x+y*y)/(b*b))**k
    return t2*l4*l1/(u2*u3), t2*u4*u1/(l2*l3)


def geometry():
    # Radius, monotonicity, two-loop height and basic uninflated endpoint
    p, q = atan_bounds(Q(1, 5))
    r, u = atan_bounds(Q(1, 239))
    pi0, pi1 = 16*p-4*u, 16*q-4*r  # Machin
    h0, h1 = Q('.29178406233514144890'), Q('.29178406233514144891')
    need(12*pi1*h0 < 11 < 12*pi0*h1)
    need(h1 < Q('.292'))
    need(exp_hi(b*b/8) < 2)
    # Uniform derivative bound |R'_k|<.35, for k>=1.
    need(Q(1, 16) < Q('.35')**2*(1-b*b/6)**3)
    need(Q('.7')*b*b < 1)
    old = Q('1.02217818073001')
    need(ratio_sq(old, h1, 1)[1] < 1)
    need(ratio_sq(Q('1.02217818073003'), h0, 1)[0] > 1)
    envelope(old, h1, Q(1))
    # The leading label test alone fails at multiplier 1.0079.
    x = Q('1.0281')
    need(ratio_sq(x, h1, 1)[1] < mu**2)
    need(ratio_sq(x, h0, 4)[0] > mu**2)
    # Narrow bracket for the new h_* rectangle in this coefficient envelope.
    x0 = Q('1.028081')
    x1 = Q('1.028082')
    envelope(x0, h1, mu)
    need(ratio_sq(x1, h0, 4)[0] > mu**2)
    print("brackets at h* and foil PASS")
    return h1


def envelope(x, y, m):
    # All labels from 24 on use positivity of the normalized series.
    vals = [(ratio_sq(x, y, j), j) for j in range(1, 24)]
    ((lo, hi), k) = max(vals)
    need(hi < m*m)
    need(all(upper < lo for (_, upper), j in vals if j != k))
    tail = ((x*x+y*y)/(b*b))**24*normalized_sq(1, b, Q(0))[1]
    tail /= normalized_sq(1, x, y)[0]
    need(tail < lo)
    return k, lo, hi


def deletion():
    need(0 < B < 1 and 3*(1-3/(3+t)) == B)
    need(3*t/(3+t) == B and A == (3/(3+t))*(1+2*t))
    need(Q('.016340')-4*(1-a)*Q('.00148') < c)
    need(Q('.020424')-4*(1-a)*Q('.00148') < i2)
    need(log1m_hi(d*c) < s*c)
    need(1 < d*exp_lo(s*c*(1-B)))
    need(mu*exp_hi(s*A*c) < y0)
    cube_cost = 5*c + 5*i2 - 5*a*Q('.00148')
    need(1 < a*d*exp_lo(s*(6*A*c-cube_cost)))
    # At either parity L >= 2^20, the free-to-periodic cut loss is below .000133.
    need(exp_lo(Q('.694')) > 2)
    loss = Q('.000133')
    need((6*20*Q('.694')+56)/2**20 < loss)
    y = y0/exp_hi(loss)
    u1_sq = (b/4)**2 * normalized_sq(2, b, Q(0))[0] / normalized_sq(1, b, Q(0))[1]
    need(4*y**6*u1_sq**3 > Q('.00148'))
    need(s*c < Q('.0161'))
    print("deletion constants PASS", float(A), float(B), float(s*c))


def rectangles(h):
    # x, half-height, coefficient cap, fugacity rate, extra price for the cut
    rows = [
        ('1.028', h, '1.007618', '.00027', '0'),
        ('1.028', Q('.292'), '1.007849', '.00004', '0'),
        ('.873', 2*h, '1.007850', '.00004', '0'),
        ('.820', Q('.644'), '1.007217', '.00065', '0'),
        ('0', Q('.9876'), '1.007828', '.00007', '0'),
        ('1.028', h, '1.007618', '.00013', '.000133'),
        ('.8725', 2*h, '1.007488', '.00026', '.000133'),
        ('0', Q('.9876'), '1.007828', '.00005', '.000019'),
    ]
    need((6*23*Q('.694')+56)/2**23 < Q('.000019'))
    for x, y, m, delta, cut in rows:
        x, m, delta, cut = map(Q, (x, m, delta, cut))
        label, lo, hi = envelope(x, y, m)
        if y in (h, 2*h):
            # Verify maximizing label at the irrational height itself.
            low = ratio_sq(x, y - 2*Q('1e-20'), label)[0]
            need(all(ratio_sq(x, y, j)[1] < low
                     for j in range(1, 24) if j != label))
            # The tail upper bound is monotone here if applied to the
            # actual u_j at the upper corner via coordinate monotonicity.
            need(((x*x+y*y)/(b*b))**24*normalized_sq(1, b, Q(0))[1]
                 < low*normalized_sq(1, x, y)[0])
        need(m*exp_hi(delta+cut) < mu)
        need(delta >= Q('.00004'))
        print("corner", float(x), float(y), "limiting label", label,
              "ratio %.12f" % (float(hi)**.5), "rate", float(delta),
              "cut", float(cut))
    need(exp_hi(Q('.0078')) < mu)  # real segment [0,b]
    # F_L target calculation and monotonicity on the stated volume range.
    l = 24576
    need(Q('.00004')*l*l - 4*15*Q('.694') > 24000)
    need(12*s*c < 1)
    need(2*Q('.00004')*l*l > 4)
    need(exp_hi(Q('.040426')) < 2)
    # Homogeneous ordinary comparison at the real terminal coupling.
    need(96*s*c < exp_lo(Q('.5')))
    need(4*Q('.0078')*l - 4*15*Q('.694') - Q('.5') > 724)
    need(4*Q('.0078')*l > 4)
    need(2**1000 > (8/Q('.9876'))**331)
    print("uniform log margin PASS")


if __name__ == "__main__":
    deletion()
    rectangles(geometry())
