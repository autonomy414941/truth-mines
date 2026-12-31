"""Exact checks of the neutral spectral-window argument, standard library only."""
from fractions import Fraction as F
from itertools import product
from math import factorial as fac


def check_scales():
    j, T, delta, q = F(1, 100), F(1, 20), -F(3, 20), F(1, 3)
    assert 0 < j < T < q
    assert 2*delta+4*q == F(31, 30)
    assert -q < 2*delta and T-q < delta and 2+delta-4*q > 0
    assert 8*j+delta == -F(7, 100)
    assert 16*j+2*delta == -F(7, 50) < 3*(j-T) == -F(3, 25)
    assert 2*(T-q) < delta and 10*j > 8*j
    print("concentration, mesh, interpolation, and character-count exponents")


def check_interpolation():
    for M in (1, 2, 3, 8, 23, 101):
        for t in range(M):
            nodes = [(i-4)*M for i in range(10)]
            weights = []
            for i in nodes:
                v = F(1)
                for k in nodes:
                    if k != i:
                        v *= F(t-k, i-k)
                weights.append(v)
            for r in range(10):
                assert sum(w*x**r for w, x in zip(weights, nodes)) == t**r
            d = t**10 - sum(w*x**10 for w, x in zip(weights, nodes))
            rem = 1
            for x in nodes:
                rem *= t-x
            assert d == rem
            if M > 1 and t:
                assert d != 0
    print("ten-node rule including its degree-ten remainder and nonaligned shifts")


def check_transfer():
    # Symmetric positive Wilson-type kernel S with eigenbasis (1,1),(1,-1).
    # Work entirely in rational arithmetic.  Extreme B kernels in [0,S]
    # suffice here for the endpoint estimates by convexity.
    for t in (F(1, 2), F(2, 3), F(5, 17)):
        lam = [F(1), t]
        S = [[(1+t)/2, (1-t)/2], [(1-t)/2, (1+t)/2]]
        for mask in product((0, 1), repeat=4):
            B = [[S[i][k]*mask[i*2+k] for k in range(2)] for i in range(2)]
            eig = [[sum((-1)**(i*a+k*b)*B[i][k] for i in range(2)
                        for k in range(2))/2 for b in range(2)] for a in range(2)]
            for L in (4, 9, 15):
                for v in range(1, L):
                    cost = sum(eig[a][b]**2*lam[b]**(v-1)*lam[a]**(L-v-1)
                               for a in range(2) for b in range(2))
                    assert cost <= 1+t**L
    # A two-sided jump to the nonzero M=4 aliases has the same block data.
    # At shifts near the center the interpolant is identically one, while
    # the finer characters alternate. This violates uniform strip control.
    for n in range(10, 200):
        spatial = lambda k: (1, 0, -1, 0)[k % 4]
        assert spatial(4*n) == 1 and spatial(4*n+2) == -1
        assert 2 > F(40, n*4)**10
    print("positive-transfer endpoint bounds and a pair of exact folded aliases")


def check_transform():
    # On S^2 integrate f(cos theta) against normalized surface measure.
    # Radial law for the polarized vector includes (1-cos^2 theta).
    unit = (1-F(1, 3))*F(4, 16)
    assert unit == F(1, 6)
    assert unit*fac(3) == 1
    # Two independent gamma(4,1)'s. Polynomial beta integral.
    beta = F(1, 4)-F(3, 5)+F(3, 6)-F(1, 7)
    assert unit**2*beta == F(1, fac(7))
    for v in range(1, 21):
        t = F(v, 7)
        assert (unit*fac(3)/(1+t)**4)**2 == F(1, (1+t)**8)
    # Symbolic-in-tau comparison of the rational Hessian and the sign-changing
    # angular factor, including the node and a point of negative polarization.
    signs = set()
    for a, b, c, tau in product(range(4), range(4), range(4), range(1, 5)):
        u = F(a*a+b*b+c*c+tau*tau)
        deriv = -sum(-2/u**2+8*x*x/u**3 for x in (a, b))/4
        assert deriv == (tau*tau+c*c-a*a-b*b)/u**3
        signs.add((deriv > 0)-(deriv < 0))
    assert signs == {-1, 0, 1}
    print("polarized massless law, gamma(8) transform and angular zeros")


def check_counting():
    # Fourier side on a 4-cycle. Probability measure on 16 bare characters
    # maps by stride 4 onto four folded ones, even with inhomogeneous weights.
    root = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    mu = [F(i+1, 136) for i in range(16)]
    assert sum(mu) == 1
    hit = sum(x*x for x in mu)
    fold = [sum(mu[k::4]) for k in range(4)]
    assert sum(x*x for x in fold) > hit
    for T in range(1, 17):
        exact = F()
        for n in range(-T+1, T):
            re, im = [sum(p*root[(n*i) % 4][d] for i, p in enumerate(mu))
                      for d in range(2)]
            exact += F(T-abs(n), T*T)*(re*re+im*im)
        assert exact >= sum(x*x for x in fold)
        if T % 4 == 0:
            assert exact == sum(x*x for x in fold)
    print("Fejer collision lower bound with genuine folding")


if __name__ == "__main__":
    check_scales()
    check_interpolation()
    check_transfer()
    check_transform()
    check_counting()
