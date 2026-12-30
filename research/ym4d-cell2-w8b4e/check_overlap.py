"""Checks of Wilson conditional overlap loss and what it implies for sampling."""
from itertools import combinations, product
from collections import defaultdict
from random import Random
from math import exp, log
import numpy as np
import mpmath as mp


def test(ok,*values):
    if not ok:
        raise ArithmeticError(values)


def geometry():
    rng = Random(160421)
    for L in (4,6,8):
        def add(x,j):
            return tuple((a+(j==k))%L for k,a in enumerate(x))
        plaq = {}
        by_edge = defaultdict(set)
        for x in product(range(L), repeat=4):
            for i,j in combinations(range(4),2):
                p = (x,i,j)
                E = ((x,i),(x,j),(add(x,i),j),(add(x,j),i))
                plaq[p] = E
                for e in E:
                    by_edge[e].add(p)
        corners = {p:set(e[:2]) for p,e in plaq.items()}
        neigh = {}
        for p,E in plaq.items():
            C = set().union(*(by_edge[e] for e in E[:2]))
            ne = set().union(*(set(plaq[q]) for q in C))
            opts = {q for e in ne for q in by_edge[e] if e in corners[q]}
            test(len(opts)<=114)
            test(len(by_edge[E[0]] & by_edge[E[1]]) == 1)
            neigh[p] = opts
        links = [(x,0) for x in product(range(L),repeat=4)
                 if x[0]==x[1]==0 and (x[2]+x[3])%2==0]
        test(len(links)==L**2//2)
        test(len(set().union(*(by_edge[e] for e in links))) == 6*len(links))
        twists = {p for p in plaq if p[1:]==(0,1) and p[0][:2]==(0,0)}
        for _ in range(6):
            for e in rng.sample(list(by_edge), L*L):
                twists ^= by_edge[e]
            test(len(twists)>=L*L)
            a = list(sorted(twists))
            rng.shuffle(a)
            blocked = set()
            assigned = []
            for p in a:
                if p not in blocked:
                    assigned.append(p)
                    blocked |= neigh[p]
            test(len(assigned)*114 >= len(twists))
            used = set()
            for p in assigned:
                refs = set().union(*(by_edge[e] for e in corners[p]))
                test(not used & refs)
                used |= refs
        print("L", L, "maximal conflict count incl self", max(map(len,neigh.values())))


def covariances():
    rng = np.random.default_rng(56789)
    mp.mp.dps = 60
    def moments(a):
        t = np.linalg.norm(a)
        if t == 0:
            return np.zeros(4),np.eye(4)/4
        s = mp.mpf(float(t))
        p = mp.besseli(2,s)/mp.besseli(1,s)
        w = 1-3*p/s-p*p
        v = a/t
        return float(p)*v,float(p/s)*np.eye(4)+float(w-p/s)*np.outer(v,v)
    cases = 0
    for beta in (.01,.1,1.,2.18,5.,50.,1.e4):
        for _ in range(40):
            a, b = rng.normal(size=(2,4))
            a = a/np.linalg.norm(a)*rng.random()*5*beta
            b = b/np.linalg.norm(b)*rng.random()*5*beta
            x, S = moments(a)
            y, T = moments(b)
            target = 2/(4+5*beta)**2
            cross = np.trace(S@T)
            test(cross > target)
            # The best possible two independent linear compensators cancel
            # both first-order terms but leave the mixed one exactly.
            for u,v in ((-y,-x),rng.normal(size=(2,4))):
                E2 = np.trace((S+np.outer(x,x))@(T+np.outer(y,y)))
                full = E2-(x@y)**2+u@S@u+v@T@v+2*u@S@y+2*v@T@x
                test(abs(full-(cross+(u+y)@S@(u+y)+(v+x)@T@(v+x))) < 2.e-12)
            cases+=1
    # A one-link conditional bound on arbitrary sign sheets is false.
    # Two changed, opposite staples have sum zero.
    a = np.array([1.,0.,0.,0.])
    test(np.linalg.norm(a+(-a))==0)
    print(cases,"mixed covariance comparisons and cancelling-staple foil passed")


def importance():
    rng = np.random.default_rng(192317)
    for _ in range(500):
        m = 21
        p,q,g = rng.exponential(size=(3,m))
        p /= p.sum()
        q /= q.sum()
        g /= g.sum()
        A = np.sqrt(p*q).sum()
        test(np.sum(q*q/p)*A*A >= 1-1.e-14)
        f,h = p*np.exp(1j*rng.normal(size=m)),q*np.exp(1j*rng.normal(size=m))
        X,Y = sum(f),sum(h)
        k = h/Y-f/X
        bound = (1-A)*(1/abs(X)+1/abs(Y))
        test(np.sum(abs(k)**2/g)>=np.sum(abs(k))**2-1.e-12)
        test(np.sum(abs(k))>=bound-1.e-12)
    # Having both real partition functions given is different from
    # estimating the ratio by a likelihood sample.
    b,L = 2.18,28
    rho = b*b*L*L/(4*(4+27*b*b))
    test(exp(2*rho)-1 > 1.e6)
    # Averaging many disjoint representative densities can completely
    # undo their individual overlap losses, so count the mixture weights.
    p = np.ones(100)/100
    states = np.eye(100)
    test(max(np.sqrt(p*states).sum(axis=1)) == .1)
    test(abs(np.sqrt(p*states.mean(axis=0)).sum()-1)<1.e-14)
    print("500 importance comparisons, real L28 log-sample floor",log(exp(2*rho)-1))


if __name__ == "__main__":
    geometry()
    covariances()
    importance()
