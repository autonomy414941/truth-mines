"""Independent model and algebra checks for the front and integer tests."""
from fractions import Fraction as Q
from math import asinh, cosh, exp, floor, log, sqrt, isclose
from random import Random


def integer_tests():
    count = 0
    for m in range(80):
        for p in range(1, 165):
            for d in (1, 2, 3, 7, 20, 73):
                s = Q(p, d)
                j = floor(s)+1
                assert s < j <= s+1
                assert j+m+1 < s+m+3
                assert s+m+1 <= j+m+1
                count += 1
    return count


def cone_cut():
    # Flat cylinder x mod 2. At the antipodal label the time of
    # emission is a maximum of the two smooth branch values.
    count = 0
    for i in range(-20, 21):
        speed = Q(i, 20)
        for j in range(1, 200):
            h = Q(1, 2048*j)
            def last(r):
                return 4+r-min(abs(1+speed*r), abs(1-speed*r))
            left = (last(0)-last(-h))/h
            right = (last(h)-last(0))/h
            d = (1-speed, 1+speed)
            assert left == min(d) and right == max(d)
            assert all(left <= x for x in d)
            count += 1
    return count


def flat_quotient():
    # Contracting Milne times a flat two-torus. The observers have
    # opposite angular momenta with bounded initial energy. Evaluate
    # the front factors at the coincident receiver.
    count = 0
    for k in range(1,12):
        p = .03*k
        for i in range(31):
            tau = exp(-i/2)
            a = p/tau
            r = asinh(a)
            D = 1+2*a*a
            assert isclose(cosh(2*r), D, rel_tol=1e-10)
            f = exp(r)
            b = (1+D)/(2*cosh(r))
            assert isclose(b, sqrt(1+a*a), rel_tol=1e-10)
            assert f >= a and b >= .999999*a
            count += 1
    return count


def pair_transport():
    # Rational unit timelike vectors via the ball model, photon
    # directions from Pythagorean triples. Formula (9) squared.
    rng = Random(35911)
    count = 0
    def vel():
        while True:
            a, b = rng.randint(-40, 40), rng.randint(-40, 40)
            if a*a+b*b < 40**2:
                # Use denominator 41^2 for an exact rational unit vector.
                den = 41**2-a*a-b*b
                return (Q(41**2+a*a+b*b,den), Q(82*a,den), Q(82*b,den))
    def pair(a,b):
        return a[0]*b[0]-a[1]*b[1]-a[2]*b[2]
    for i in range(8000):
        u, v, w = vel(), vel(), vel()
        t = Q(rng.randint(-200, 200), 71)
        k = (1, (1-t*t)/(1+t*t), 2*t/(1+t*t))
        D = pair(v,w)
        assert D >= 1 and pair(u,u) == pair(v,v) == pair(w,w) == 1
        assert pair(k,k) == 0 and pair(k,u) > 0
        S = tuple(x+y for x,y in zip(v,w))
        assert pair(S,S) == 2+2*D and pair(S,v) == 1+D
        # Squared observer norm of bisector in the v rest frame.
        assert -1+2*pair(S,v)**2/pair(S,S) == D
        rec = pair(k,u)
        # The pair term costs only a single boost factor.
        assert (1+D)*rec <= pair(S,u)*pair(k,S)
        assert pair(S,u) <= 2*max(pair(u,v),pair(u,w))
        assert D*rec**2*pair(S,S)/pair(k,S)**2 <= (
            2*(1+D)*rec/pair(k,S))**2
        count += 1
    return count


def aligned():
    count = 0
    # In the receiver rest frame take the photon in the +x direction.
    # The two rapidities are logs of the positive factors a,b.
    for i in range(-120,121):
        a = Q(2)**i
        for j in (-120, -40, -1, 0, 1, 40, 120, i, -i):
            b = Q(2)**j
            D = (a/b+b/a)/2
            cost = (1+D)/(1/a+1/b)
            assert cost == (a+b)/2 <= max(a,1/a,b,1/b)
            count += 1
    return count


def off_center():
    # Minkowski geometry. Initial cuts are balls of radii r<R
    # with center displacement c. Emitter direction omega on the
    # outer ball has omega dot c = d. The incoming affine front
    # remains regular before the focal center at time R.
    count = 0
    for R in range(5,47):
        for r in range(1,R-1,3):
            c = Q(R-r-1,3)
            for i in range(-6,7):
                d = c*Q(i,6)
                s = (R**2-2*R*d+c*c-r**2)/(2*(R-d+r))
                def sign(t):
                    return (R-t)**2-2*(R-t)*d+c*c-(r+t)**2
                assert s > 0 and s < R and sign(s)==0
                j = floor(s)+1
                assert sign(s/2)>0 and sign(j)<0
                for n in (0,1,3,11,20):
                    if s+n+3 <= R:
                        assert j+n+1 < R
                    if j+n+1 <= R:
                        assert s+n+1 <= R
                    count += 1
    return count


def clock_checks():
    count = 0
    # Q(t)=(1-t)^(-a), I(0)=0. Test the inverse and condensation
    # on the incomplete and the infinite constant-clock examples.
    for a in (1, 1.0001, 1.02, 1.25, 1.5, 2, 3, 4, 10, 100):
        def remaining(u):
            return exp(-u) if a == 1 else exp(-log(1+(a-1)*u)/(a-1))
        for i in range(31):
            b = 2**i
            q = remaining(b)
            z = remaining(2*b)
            assert b*z**a-1e-11 <= q-z <= b*q**a+1e-11
            count += 1
    for j in range(2,20):
        length = Q(j,3)
        for m in range(1,100):
            v = length*(1-Q(1,2**m))
            assert v < length and length-v == length/Q(2**m)
            count += 1
    return count


if __name__ == "__main__":
    values = [f() for f in (integer_tests, cone_cut, flat_quotient,
                            pair_transport, aligned, off_center, clock_checks)]
    print("Front integral cases", values, "total", sum(values))
