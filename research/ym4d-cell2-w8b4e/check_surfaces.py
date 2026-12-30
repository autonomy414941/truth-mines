"""Closed-sign connectivity, area projection and local transport checks."""
from collections import defaultdict
from itertools import product, combinations
from random import Random
from math import exp,log,cos,sqrt,pi,sin
import numpy as np

rng=Random(87143)


def check(ok,*x):
    if not ok:
        raise ArithmeticError(x)


def neighbors(x,i,L):
    v=list(x)
    v[i]=(v[i]+1)%L
    return tuple(v)


def test(L,density,rep):
    sites=list(product(range(L),repeat=4))
    U={(x,i): int(rng.random()<density)
       for x in sites for i in range(4)}
    offset = [rng.randrange(L),rng.randrange(L)]
    def flux(x,i,j):
        seam=(i,j)==(0,1) and list(x[:2])==offset
        return seam^U[x,i]^U[x,j]^U[neighbors(x,i,L),j]^U[neighbors(x,j,L),i]
    S={(x,i,j) for x in sites for i,j in combinations(range(4),2) if flux(x,i,j)}
    conn=defaultdict(set)
    for x in sites:
        for a in combinations(range(4),3):
            F=[]
            for k in a:
                i,j=sorted(set(a)-{k})
                F += [(y,i,j) for y in (x,neighbors(x,k,L)) if (y,i,j) in S]
            check(len(F)%2==0)
            for f in F:
                conn[f].update(F)
    count=0
    while S:
        found={S.pop()}
        q=list(found)
        while q:
            extra=conn[q.pop()]-found
            S.difference_update(extra)
            q.extend(extra)
            found.update(extra)
        V=defaultdict(int)
        for x,i,j in found:
            if (i,j)==(0,1):
                V[x[2:]]^=1
        check(sum(V.values()) in (0,L*L))
        if sum(V.values())==0:
            continue
        count+=1
        for step in (1,2,3):
            widths=L//step
            def label(x):
                return tuple(min(y//step,widths-1) for y in x)
            blocks={label(x) for x,i,j in found}
            check(len(blocks)>=widths**2)
            subset={blocks.pop()}
            s=list(subset)
            while s:
                x=s.pop()
                for delta in product((-1,0,1), repeat=4):
                    z=tuple((v+j)%widths for v,j in zip(x,delta))
                    if z in blocks:
                        blocks.remove(z)
                        subset.add(z)
                        s.append(z)
            check(not blocks)
    check(count%2==1,L,density,rep)


def defects():
    for L in (4,6,8):
        for d in (0.,.001,.02,.3,.5,1.):
            for i in range(3):
                test(L,d,i)
    # Projection counts alone, after forgetting the cube equations,
    # do not imply a connected surface. Use alternating base locations.
    L=16
    broken={((a+b)%2*(L//2),0,a,b) for a,b in product(range(L),repeat=2)}
    check(len(broken)==L**2)
    check(not any(neighbors(x,i,L) in broken for x in broken for i in range(4)))
    print("54 sign backgrounds and a disconnected foil passed")


def entropy():
    # Projection and walk costs on coarse tori.
    for m in (2,3,4,6,17,503,1000000):
        for s in (m**2,m**3,m**4):
            check(4*log(m)+2*(s-1)*log(80) <= 11*s)
    # Verify the Haar-conditional variance inequality for sparse
    # measure-preserving pulls with arbitrary exterior parameters.
    for i in range(100):
        N=rng.randrange(5,200)
        v=np.array([rng.uniform(-3.,3.) for j in range(N)])
        w=list(range(N))
        rng.shuffle(w)
        B=rng.uniform(.1,20.)
        u=np.array([rng.uniform(-B,B) for j in range(N)])
        p=np.exp(u-u.max());p/=sum(p)
        lhs=p@((v-p@v)**2)
        rhs=min(p)*N*np.mean((v-v[w])**2)/4
        check(lhs>=rhs-1.e-14)
        a=(p@np.exp(.3*v))*(p@np.exp(-.3*v))
        check(a>=1+.09*lhs-1.e-13)
    print("coarse walk charges and 100 conditional variance checks passed")


def rates():
    # Staple rotations can be affected by at most 72 local terms.
    a=.1
    lower=lambda x: x*x/2-x**4/24
    g1=2*lower(5*a)-26*a*a/2-4*(2*a)**2/2
    g2=3*lower(4*a)-44*a*a/2
    check(min(g1,g2)>.016)
    check(min(g1,g2)-72*12*1.e-6>.015)
    # One and two parallel panels are not certificates.
    check(2*(1-cos(4*a))-32*(1-cos(a))<0)
    print("conservative analytic gains",g1,g2)


def quotient():
    # At most six marked faces per positive link. When selecting one
    # 01 face per plane the face boundaries have no common edge.
    for k in (2,3,6,9,15,25,50):
        ax=1/(200*k)
        for i in range(1,160):
            ratio=1+i*.07  # component size divided by n
            check(max(1-ax*ratio, (1-ax)*ratio/6)>=1-6*ax-1.e-14)
        threshold=2*sin((pi-2*ax)/8)
        for i in range(500):
            angles=np.array([rng.random() for j in range(4)])
            angles*=(pi-2*ax)/sum(angles)
            if max(angles)<=pi/2:
                check(max(2*np.sin(angles/2))>=threshold-1.e-14)
                check(sum(4*np.sin(angles/2)**2)>=4*threshold**2-1.e-14)
    check(abs(16*sin(pi/8)**2-(8-4*sqrt(2)))<1.e-14)
    print("angle budgets and projected-area counts passed")


if __name__=="__main__":
    defects()
    rates()
    entropy()
    quotient()
