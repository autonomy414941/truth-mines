"""Stress tests for rank-ordered joint tails and the energy restart."""
import numpy as np
from math import sqrt, log, exp, comb
from stencil import (check, ONE, average, unit, norm, link, move, adj,
                     path_product, expq)


def rank_transfer():
    # One coarse cell with one anomalous link generates 16^h descendants
    # of relative size 2^{-h/2} measured in their natural fluctuation units.
    for j in (1, 4, 8, 15, 30):
        rank = 16**j
        x = 2**(-.5*j)
        check(abs(x*rank**.125-1) < 1.e-13, 'critical tail exponent')
        check(abs(x*rank**.5-2**(1.5*j)) < 1.e-12, 'strong rank obstruction')
    # For disjoint child cubes, arrange the largest errors together, or
    # scatter them adversarially. Check both L2-to-L4 and L4-to-L8 steps.
    rng = np.random.default_rng(237)
    for lev in range(1, 5):
        count = 16**lev
        rank = np.arange(1, count+1)
        h = 1+np.log(count/rank)
        p = 1.e4
        data = np.sqrt(h)+sqrt(p)*rank**(-.125)
        av4 = (np.cumsum(data**4)/rank)**.25
        check(np.all(av4 <= 2*data), 'fourth moment of ordered errors')
        for block in [1, 16, 256]:
            if block > count:
                continue
            for array in [data, data[::-1], rng.permutation(data)]:
                out = np.sqrt((array**2).reshape(-1, block).mean(1))
                den = data[block-1::block]
                check(np.all(np.sort(out)[::-1] <= 2*den), 'quadratic averaging')
    R = np.arange(1., 2.**19)
    # At exponent 1/4 the fourth-power sum has a logarithmic excess.
    check(1/R[0]+sum(1/R[1:]) > 13, 'borderline rank loss')
    print('descendant ranks, reordered fourth moments and endpoint loss passed')


def frame_test():
    # Normalize by sqrt(d/A). Compare aggregation from all higher grids
    # to direct control from the fine grid, with one coarse anomaly.
    worst = 0.
    for k in [0, 1, 4, 8, 16, 32, 100, 180]:
        for l in range(0, 4*k+1, max(1, k//3)):
            r = 2.**l
            for p in [1., 100., 1.e14, 2.**130]:
                h = 1+(4*k-l)*log(2.)
                rhs = sqrt(h)+sqrt(p)*r**(-.125)
                val = 0.
                for j in range(k+1):
                    s = max(1., r/16.**j)
                    a = 1+4*(k-j)*log(2.)-log(s)
                    val += (sqrt(max(1., a))+sqrt(p/s))*2.**(-.5*j)
                worst = max(worst, val/rhs)
    print('frame ancestor ratio max', worst)
    check(worst <= 5., 'coarse-to-fine ordered bound')


def union():
    for n in (1, 4, 64, 256, 1024):
        v = sum(exp(log(comb(n, k))-4*k*(1.+log(n/k))) for k in range(1, n+1))
        check(v <= .1/n**2, 'rank union')
    print('rank union over subsets passed')


def site_weights():
    rng = np.random.default_rng(414)
    for k in [8, 32, 256, 2048]:
        data = np.zeros((k, k))
        data[:, 0] = sqrt(log(k))
        # A set of k sites, one from each cell, takes all the mass.
        # The largest cell average underestimates its mean by exactly k.
        worst = np.mean(data[:, 0]**2)
        naive = np.max(np.mean(data**2, axis=1))
        check(abs(worst/naive-k) < 1.e-9, 'sparse site counterexample')
        for z in [data, abs(rng.normal(size=(k, k)))]:
            cut = np.log(np.mean(np.exp(z**2), axis=1))
            for n in [k, k*k//3, k*k]:
                sel = np.argpartition(z.ravel(), -n)[-n:]
                w = np.bincount(sel//k, minlength=k).astype(float)/n
                live = w > 0.
                exact = np.mean(z.ravel()[sel]**2)
                est = w@cut+sum(w[live]*np.log(k/(n*w[live])))
                check(exact <= est+1.e-11, 'conditional exponential estimate')
                check(est <= w@cut+log(k*k/n)+1.e-11, 'entropy of cell weights')
    print('sparse site counterexample and exponential repair passed')


def recursion():
    # Test scaled scalar majorants for arbitrary sparse n-grid tests.
    # Contributions propagate through one average per dyadic D <= n
    # and one quadratic source per d < D.
    worst = 0.
    for k in [1, 7, 12, 31, 75, 150]:
        for j in sorted({0, k//2, k-1, k}):
            for l in sorted({0, (k-j), 4*(k-j)}):
                r = 2.**l
                h = 1.+(4*(k-j)-l)*log(2.)
                for p in [1., 3., 1000., 1.e10, 2.**100]:
                    # m/A controls the admissibility margins for both terms
                    a = 2.**(-44)/(1.+k+p)
                    S = 2.**(j-k)*a
                    q = sqrt(p)*r**(-.125)
                    A, B = 32., 2.**20
                    goal = A*sqrt(S)*(sqrt(h)+q)+B*S*(1+j)*h
                    val = 0.
                    for D in range(j+1):
                        T = a*2.**(D-k)
                        g = h+4*(j-D)*log(2.)
                        val += sqrt(T)*(sqrt(g)+q)
                        # From binary decomposition and noise at each d
                        val += T*((1+D)*g+q*q)
                        for d in range(D):
                            x = a*2.**(d-k)
                            e = A*sqrt(x)*(sqrt(g)+q*2.**((d-D)/2))
                            e += B*x*(1+d)*g
                            val += 2.**(D-d)*e**2
                    worst = max(worst, val/goal)
    print('sparse nonlinear induction, worst normalized ratio', worst)
    check(worst <= 1., 'sparse nonlinear induction')


def restart():
    # Take B u^2/m = R. To get a fixed fraction of the energy charge
    # at scale d, need R*m/d >= C*(m/d)^4. Also check the ultraviolet cap.
    for j in [1, 3, 5, 10, 19, 55, 100]:
        m = 2.**j
        for l in [0, 2, 4, 12, 3*j-1, 3*j, 3*j+4, 6*j]:
            R = 2.**l
            x = min(m, 2.**(l//3))
            best = min(R*m, R**(4./3))
            check(x**4 <= x*R and x*R >= .499*best, 'dyadic restart')
            # Exponent demanded by a square-root large-rectangle bound
            # on a smooth constant-flux background with q_d ~ u*(d/m)^2.
            # Only scales with R*(d/m)^3 >= 1 can charge a probe.
            charges = [R*2.**i for i in range(j+1) if l >= 3*i]
            check(max(charges) == R*x, 'maximal smooth flux charge')
    print('restart power and flux benchmark passed')


def flux():
    # Quantized 12-flux, including seam plaquettes. Two true 4D steps.
    L = 16
    m = 4
    a = 2*np.pi/L**2
    u = np.broadcast_to(ONE, (L,)*4+(4, 4)).copy()
    x = np.arange(L)
    def e(t):
        return expq(t[..., None]*np.array([1., 0., 0.]))
    u[..., 0, :] = e(a*x[None, :, None, None])
    u[:, -1, :, :, 1, :] = e(-a*L*x[:, None, None])
    for d in [1, 2, 4]:
        h, v = link(u, 0), link(u, 1)
        p = path_product(h, move(v, 0), adj(move(h, 1)), adj(v))
        check(np.max(abs(p-e(np.array(-a*d**2)))) < 2.e-14, 'constant seam flux')
        if d < m:
            M = average(u)
            check(norm(M).min() > .95, 'flux means')
            u = unit(M)
    print('periodic constant flux, final chord', norm(p[0, 0, 0, 0]-ONE).item())
    # In the joint rectangle counterexample the total charge per active
    # disjoint packing is bounded by R times the maximal active m/d.
    rng = np.random.default_rng(714)
    for j in range(1, 21):
        for R in [1., 3., 2.**(2*j), 2.**(4*j)]:
            scale = 2.**(-rng.integers(0, j+1, size=200))
            volume = rng.random(len(scale))
            volume /= volume.sum()
            n = volume/(scale**4)
            cost = n*np.maximum(R*scale**3-1., 0.)
            cap = R*min(2**j, R**(1/3))
            check(sum(cost) <= cap*1.00000001, 'unbounded mixed probe charge')
    print('all mixed active scales fit the cap')


if __name__ == '__main__':
    rank_transfer()
    frame_test()
    union()
    site_weights()
    recursion()
    restart()
    flux()
