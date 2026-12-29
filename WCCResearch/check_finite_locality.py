"""Exact checks for reversing compact Cauchy graphs and the finite exit test.

The examples do not check the hyperbolic or elliptic existence theorems.
The excised spacetime is deliberately nonmaximal.
"""
from fractions import Fraction as F
from itertools import product
import random


def require(ok, what):
    if not ok:
        raise AssertionError(what)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def m(a,b):
    return dot(a[1:], b[1:])-a[0]*b[0]


def graph():
    # Initial surface is flat, present graph has arbitrary slope p.
    # Contravariant components of grad_h f = (I-pp*)^{-1}p.
    rng = random.Random(5810)
    seen = 0
    slopes = [(F(1)-F(1,10**k), F(0), F(0)) for k in (1,5,30,100)]
    slopes += [tuple(F(rng.randrange(-100,101), 101) for j in range(3))
               for i in range(4000)]
    for p in slopes:
        a = dot(p,p)
        if a >= 1:
            continue
        gamma_sq = 1/(1-a)
        grad = [gamma_sq*x for x in p]
        require([x-j*dot(p,grad) for x,j in zip(grad,p)] == list(p),
                'raising a one-form uses induced metric')
        grad_embedded = [dot(p, grad), *grad]
        require(1+m(grad_embedded,grad_embedded) == gamma_sq,
                'future branch coefficient')
        # sqrt(1+|df|_h^2) times the tilted normal is gamma^2*(1,p).
        V = [gamma_sq*x-y for x,y in zip([1,*p],grad_embedded)]
        require(V == [1,0,0,0] and m(V,V) == -1, 'recover old normal')
        for i in range(3):
            tangent = [p[i]]+[int(i == j) for j in range(3)]
            require(m(V,tangent) == -p[i], 'signed graph shift')
            tangent[0] -= p[i]
            require(m(V,tangent) == 0, 'inverse endpoint perpendicular')
        if a:
            bad = [gamma_sq*x+y for x,y in zip([1,*p],grad_embedded)]
            require(bad != V and [1,*p] != V, 'wrong gradient sign and wrong velocity')
        seen += 1
    print('PASS ', seen, 'graph normals, including nearly null slopes and wrong inverse signs')


def exit_test():
    # Remove the closed future cone of (tau, center) in Minkowski.
    # A possible missing point (s,x) on its boundary satisfies
    # s = tau+|x-center|; its initial footprint fits in the closed ball
    # of radius s+|x|, with infimum tau+|center| attained at x=0.
    seen = 0
    for T, c, shift in product(range(1,11), range(-13,14), range(-6,7)):
        tau, center = F(T, 3), F(c, 6)
        min_R = tau+abs(center)
        R = min_R+F(shift,100)
        require(R > 0, 'valid test radius')
        # Sample axial positions, including the exact minimizing interval.
        f = lambda x: tau + abs(x-center)+abs(x)
        distances = [f(F(i,6)) for i in range(-30,31)]
        require(min(distances) == min_R, 'threshold radius')
        compact = R < min_R
        require(compact == all(r > R for r in distances), 'closed versus open domain')
        if not compact:
            # Central vertical thread, no last point in the excised model.
            for k in (1,2,5,101,10001):
                s = min_R*(1-F(1,k+1))
                require(0 < s < tau+abs(center) and s <= R, 'trapped label')
        if shift == 0:
            require(not compact, 'borderline case lost the closed trace')
        seen += 1
    print('PASS ', seen, 'closed-ball tests on a nonmaximal flat model')


if __name__ == '__main__':
    graph()
    exit_test()
