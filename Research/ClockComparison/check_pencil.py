"""Tests for pencil.tex. Constants, time scales and the moment filter."""
from fractions import Fraction as Q
from math import comb, factorial


def margins():
    # The chord from the common past and the stopping height.
    e = Q(1,100)
    d = Q(1,16)
    speed = Q(101,100)
    err = e+speed*(1+d+e)
    assert err<Q(111,100)
    assert (err+e)/(4-d-2*e)<Q(3,10)
    assert Q(94,100)*(5-e)>Q(102,100)*4
    assert Q(11,10)*Q(3,10)<1
    # Support in proper time relative to the assigned scale.
    assert (1-e)*(Q(1,8)-Q(1,16))>Q(1,25)
    assert (1+e)*(Q(1,3)-Q(1,32))<Q(7,20)
    assert (1-e)*(Q(3,5)-Q(1,16))>Q(1,2)
    mindepth = (Q(1,2)-Q(21,50))*Q(9,10)*(1-Q(1,4)*Q(3,2))
    assert mindepth>Q(1,40)
    assert Q(2,5)-Q(7,20)>Q(1,25)
    assert Q(21,50)*2*Q(6,5)<3
    assert 3*((1+Q(1,10000))**2-1)<Q(1,80)
    print("Two-chart chord, pole time, cone depths and proper-time margins passed")


def moment(k,n):
    # Integral of z^k times the (n+2)th derivative of
    # [z(1-z)]^(n+5) on [0,1] computed by expanding the polynomial.
    return sum(Q((-1)**j*comb(n+5,j)*factorial(n+5+j),
                 factorial(3+j)*(4+j+k)) for j in range(n+6))


def filters():
    for n in (1,4,12,27,65):
        vals = [moment(k,n) for k in range(n+3)]
        assert not any(vals[:-1]) and vals[-1]!=0
        # An affine change of support preserves all vanishing moments.
        x,y = Q(1,7),Q(1,6)
        assert Q(1,8)<x<x+y<Q(1,3)
        for k in range(n+2):
            assert sum(comb(k,j)*x**(k-j)*y**j*vals[j] for j in range(k+1))==0
    for ratio in [Q(5,4),2,7,19,Q(221,7)]:
        n = int(4*ratio)
        assert Q(n+2,4)>ratio
    print("Exact affine pulse moments to orders 1, 4, 12, 27, 65 and strict filter gain")


def plane():
    # The optical equation with trace-free constant tide diag(+s^2,-s^2,0).
    # At unit length the area ratio is sin(s)*sinh(s)/s^2,
    # leading deficit s^4/90, whereas every tidal test is O(s^2).
    # Check reverse direction, near flatness and approach to conjugacy.
    import mpmath as mp
    mp.mp.dps = 100
    for sign in (-1,1):
        for ss in ("1e-20","1e-5",".002",".6","1.4","3.14"):
            s = mp.mpf(ss)
            d = 1-mp.sin(s)*mp.sinh(s)/s**2
            response = sign*s*s
            assert 0<d<1
            assert response**2/110 < d <= response**2/89
            if s<mp.mpf("1e-3"):
                assert abs(d/response**2-mp.mpf(1)/90)<mp.mpf("1e-13")
    print("Vacuum three-dimensional screen deficit vs squared tide up to the first focus")


def scales():
    for alpha in (Q(1,5000),Q(1,200),Q(1,100)):
        c = Q(3,5)
        beta = Q(1,12)
        assert alpha<beta<c/6
        # The w_+ and W scales on a path at arbitrary u
        for u in (Q(0), Q(9,20), Q(99,100)):
            w = -alpha
            wp = w/8
            W = w/4
            J = u/2-3*w/8
            assert w-wp-W==5*w/8
            assert w-u-W==-2*J
        # Decay rate for a dyadic sum and the role of the perturbation.
        assert -(c/3+alpha)+2*beta<0
        assert sum(Q(1,2)**k for k in range(256))<2
    print("All three width scales and the dyadic volume bound passed")


if __name__ == "__main__":
    margins()
    filters()
    plane()
    scales()
