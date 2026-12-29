"""Exponent and concentration checks for fifth.tex."""
from fractions import Fraction as Q
from math import isclose


def exponents():
    for i in range(33):
        qinv = Q(i,128)
        a = 1-2*qinv
        t = 1/(2*a)   # weight of the q norm in the L4 interpolation
        assert (1-t)/2+t*qinv==Q(1,4)
        assert Q(1,2)<=a<=1 and Q(1,2)<=t<=1
        assert a/2 == Q(1,2)-qinv
        assert 2+a/2 == Q(5,2)-qinv
        rho = Q(2,3)
        gamma = Q(9,10)
        assert (2*rho-1)*a >= Q(1,6)
        power = -4*rho*(1-gamma)+2*gamma*(1-rho)
        assert power==(10*gamma-8)/3>0
        nu = min((1-rho)*gamma,(2*rho-1)*a)
        # L4^4 = O(T^(2nu)), L6^6 = O(T^(-6rho)).
        x = Q(1,12)
        assert 2*nu*(1-x/2)-6*rho*x/2>0
        p = 3+x/2
        assert 2*(p-1)==4+x and p>3
        for j in range(16):
            D = 2+Q(j,15)
            beta = a*(D-2)/2
            assert 2+2*beta/a==D
            assert (D-2)/2-beta/a==0
            assert beta<=a/2
    print("all q in a mesh including 4 and infinity, trace and dimension threshold passed")


def cell_tests():
    # Equal splitting maximizes the sum with power 2 gamma.
    # For the chosen grid T=2^(-3i), h=2^(-2i).
    for i in range(1,14):
        T = 2.0**(-3*i)
        h = 2.0**(-2*i)
        gamma = 0.9
        N = h**(-4)
        m = (T/h)**2
        uniform = N*(m/N)**gamma
        assert isclose(uniform,T**((10*gamma-8)/3),rel_tol=1e-12)
        for n in (1,16,256,N**.5):
            assert n<=N and n*(m/n)**gamma<=uniform*(1+1e-12)
        # Local loss from expanding up to four inverse derivatives.
        for k in range(1,5):
            u = 3.999
            P = 10000
            weight = (1/(4*k)-1/P)/(1/u-1/P)
            assert gamma < weight*k <= 1
    print("concentrated and distributed cell errors and Jacobian costs passed")


def concentration():
    # A scalar unit L2 pulse makes the estimate critical. This tests
    # the Holder step only and is not a vacuum spacetime construction.
    for i in range(2,20):
        T = 2.0**(-i)
        volume = T*T
        R = 1/T
        connection = 1.0
        assert R**2*volume==1 and connection**2*volume==T**2
        assert R**2*connection*volume==1
        for p in (4,8,16,48):
            a = 1-2/p
            K = R*volume**(1/p)
            assert isclose(T*K**(1/a),1)
        assert R*volume**(1/2.1)>1
    print("critical scalar pulse saturates all the energy Holder exponents")


if __name__=="__main__":
    exponents()
    cell_tests()
    concentration()
