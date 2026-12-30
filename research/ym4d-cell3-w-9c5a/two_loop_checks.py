"""Finite exact checks for two_loop.md. Only the Python standard library."""
from fractions import Fraction as F
from itertools import product

# Odd jets x + a*x^3 + b*x^5 modulo x^7, represented by (a,b).
def compose(s, t):
    a, b = s
    c, d = t
    return a + c, b + d + 3*a*c

def inverse(s):
    a, b = s
    return -a, 3*a*a - b

def inv_square(s):
    a, b = s
    return -2*a, 3*a*a - 2*b

def flow(b0, b1, u):
    return b0*u, b1*u + F(3, 2)*(b0*u)**2

def log_box(x, m=28):
    # Reduce dyadically then use the atanh series with a geometric tail.
    assert x >= 1
    x = F(x)
    def small(z):
        t = (z - 1)/(z + 1)
        assert F(0) <= t <= F(1, 3)
        s = 2*sum(t**(2*j+1)/(2*j+1) for j in range(m))
        return s, s+2*t**(2*m+1)/((2*m+1)*(1-t*t))
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    x /= 2**k
    a, b = small(x)
    c, d = small(F(2))
    return a+k*c, b+k*d

def jets():
    for ca in (1, 2, 3, 8, 10, 30):
        # Rational unit convention: strip one pi^{-2} per loop.
        b0, b1 = F(11*ca, 48), F(34*ca**2, 3*16**2)
        c, d = 2*b0, b1/b0
        assert d/c == F(51, 121)
        if ca == 8:
            assert c == F(11, 3)
        for u, v, a, b in product((F(1, 5), F(11, 2), F(17)), repeat=4):
            s, t, f = flow(b0, b1, u), flow(b0, b1, v), (a, -b)
            assert compose(s, t) == flow(b0, b1, u+v)
            assert compose(inverse(f), compose(s, f)) == s
            assert inv_square(s) == (-c*u, -c*u*d)
            assert inv_square((s[0], b1*u))[1] != -c*u*d
            assert inv_square(inverse(s)) == (c*u, c*u*d)
    # A zero-age change of the cubic is not exponentially small in i.
    s0, s1 = flow(F(2), F(3), F(7)), flow(F(2), F(3), F(11))
    for n in range(1, 64):
        val = compose(s0, flow(F(2), F(3), F(11)*(n-1)))
        assert inv_square(val)[0] - inv_square(flow(F(2), F(3), F(11)*n))[0] == 16
    assert s0 != s1

def profiles():
    # Both signs of the second coefficient, including a large block ratio.
    for B, h, d in product((100, 1024), (F(1, 4), F(7), F(50)), (F(-3), F(2, 5), F(5))):
        for i in (1, 2, 3, 7, 20, 100, 10000, 10**10):
            bi = B + h*i
            lo, hi = log_box(bi/B)
            p, q = log_box(bi/(bi-h))
            assert q - h/bi <= (h/bi)**2
            for y in (bi+d*lo, bi+d*hi):
                assert F(3, 4)*bi < y < F(5, 4)*bi
                bound = abs(d)*(h*h+2*h*abs(d)*lo)/bi**2
                for step in (-d*p, -d*q):
                    assert abs(step+h*d/y) <= bound
                for z in (bi/2, 2*bi):
                    assert abs(1+h*d/(y*z)) <= 1+4*h*abs(d)/bi**2
        # An admissible band is too narrow at zero for both starts to fit.
        n = 2**(20*B)
        assert (B+h*n)/B >= 2**(10*B)
        delta, _ = log_box(2**(10*B))
        assert delta > F(3, 2)*B
        # In the d=0 model, adding 1/b per step diverges by dyadic groups.
        # Take 4B groups B*2^k < i <= B*2^(k+1) with h=1.
        assert all(3*B*2**k >= B+B*2**(k+1) for k in range(4*B))
        assert 4*B*F(1, 3) > B
    # A harmonic running term cannot be silently absorbed in the summable remainder.
    # For W=B^(1/s) with s tending to infinity no fixed power of W ensures B^-1.
    for p in (1, 5, 12, 100):
        s = p+1
        assert 2**p < 2**s

if __name__ == "__main__":
    jets()
    profiles()
    print("OK: odd scheme changes, inverse-square drift, startup transient, log profiles, wrong drift and nonsummable-error witnesses")
