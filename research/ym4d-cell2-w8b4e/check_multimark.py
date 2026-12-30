"""Finite-state checks of endpoint compression with several temporal arcs.
This is a toy gauge-invariant transfer, not a Wilson cubature.
"""
from itertools import product
from math import cos, exp, pi, prod, factorial, comb
import numpy as np


def need(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def model(m, b, h, arcs):
    # State consists of an invariant spin and two cyclic endpoint variables.
    x = np.arange(m)*2*pi/m
    states = np.array(list(product((-1, 1), range(m), range(m))))
    s = states[:,0]
    n = len(states)
    X = x[states[:,1:]]
    G = X[:, None, :]-X[None, :, :]
    kernel = np.exp(.17*s[:,None]*s[None,:]
                    + b*(1+.63*s[:,None]*s[None,:])*np.cos(G).sum(-1))/n
    need(np.linalg.eigvalsh(kernel).min() > -1.e-10)
    f = [np.cos(X[:,0]), np.sin(X[:,1])]
    active = [[i for i, (j, t, r) in enumerate(arcs) if (v-t)%h < r]
              for v in range(h)]
    for v in range(h):
        need(len(active[v]) == len({arcs[i][0] for i in active[v]}))
    charges = {0: np.ones_like(G)/m, m: (abs(G)<1.e-9).astype(float)}
    for k in (1,2):
        charges[k] = (1+sum(2*np.cos(j*G) for j in range(1,k+1)))/m
    zero = (0,)*len(arcs)
    max_index = (2,)*len(arcs)
    def coefficient(cut):
        T = {zero: np.eye(n)}
        for indices in active:
            stop = [0,0]
            for i in indices:
                stop[arcs[i][0]] = cut
            P = ((s[:,None] == s[None,:])
                 *charges[stop[0]][:,:,0]*charges[stop[1]][:,:,1])
            need(np.max(abs(P@P-P)) < 1.e-11)
            U = {}
            for d in product(range(3), repeat=len(indices)):
                a = [0]*len(arcs)
                M = kernel.copy()
                for i,l in zip(indices,d):
                    a[i] = l
                    g = f[arcs[i][0]]
                    M *= (g[None,:]-g[:,None])**l/factorial(l)
                B = P@M@P
                for v,D in T.items():
                    w = tuple(i+j for i,j in zip(a,v))
                    if max(w)<=2:
                        U[w] = U.get(w,0)+D@B
            T = U
        return np.trace(T[max_index])/np.trace(T[zero])

    # Sum directly over periodic invariant spins. The free increments
    # on each forest of active endpoints have independent tilted laws.
    p = {j: np.exp(b*(1+.63*j)*np.cos(x)) for j in (-1,1)}
    val = {j: exp(.17*j)*u.mean()**2 for j,u in p.items()}
    mom = {j: u@np.cos(x)/u.sum() for j,u in p.items()}
    wsum = target = 0.
    for y in product((-1,1),repeat=h):
        d = [y[v]*y[(v+1)%h] for v in range(h)]
        w = prod(val[j] for j in d)
        wsum += w
        for _,t,r in arcs:
            w *= (1-prod(mom[d[(t+v)%h]] for v in range(r)))/2
        target += w
    target /= wsum
    a, c, wrong = (coefficient(k) for k in (m,2,0))
    need(abs(a-target)+abs(c-target)<1.e-11, target, a,c)
    need(abs(wrong-target)>.0001, target,wrong)
    return target,wrong


def forest():
    # Two cyclic families whose active intervals have no common cut.
    good = [(0,6,2), (1,0,4), (0,3,2), (1,5,1)]
    times = [set() for _ in range(2)]
    cover = set()
    for j,t,r in good:
        u = {(t+i)%7 for i in range(r+1)}
        need(not u.intersection(times[j]))
        times[j].update(u)
        cover.update((t+i)%7 for i in range(r))
    need(len(cover)==7)
    for b in (.2,1.4):
        print("wrapping forest, full coefficient and incorrect vacuum",
              model(7,b,7,good))
    # Single endpoint covered for a whole period. Identity gauge on
    # that cycle forces zero total increment; independent ones do not.
    m = 7
    x = np.arange(m)*2*pi/m
    p = np.exp(np.cos(x))
    need(1-(p@np.cos(x)/p.sum())**7 > .9)


def overlap():
    # A repeated variable need not have a joint subgaussian estimate
    # at one fixed moment order, no matter its own tail. Gaussian test.
    for r in (5,15,50,100):
        value = prod(2*i-1 for i in range(1,r+1))
        need(value**(1/r) > .6*r)
    # The multivariate charge budget is the product of the individual
    # budgets. Test staggered on/off steps and varied moment orders.
    for n in range(1,501):
        need(comb(2*n+4,4)**2 <= 225**n)
    print("full-cycle foil, overlap foil and 500 endpoint budgets passed")


if __name__ == "__main__":
    forest()
    overlap()
