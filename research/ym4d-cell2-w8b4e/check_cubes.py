"""Tests of gauge interpolation in a small cube and the twisted center saddle."""
from itertools import product, combinations
from collections import Counter
from math import cos, log, sin, pi
import numpy as np
from line_lab import su, star, norm

rng = np.random.default_rng(430581)
I = np.eye(2,dtype=complex)
E = np.eye(4,dtype=int)


def require(ok,*w):
    if not ok:
        raise ArithmeticError(w)


def translate(x,i,a=1):
    return tuple(np.array(x)+a*E[i])


def boundary(f):
    x,i,j=f
    return [(x,i),(translate(x,i),j),(translate(x,j),i),(x,j)]


def coboundary(e):
    x,i=e
    return [(y,min(i,j),max(i,j))
            for j in range(4) if j!=i for y in [x,translate(x,j,-1)]]


def phase(s):
    return np.diag([np.exp(1j*s),np.exp(-1j*s)])


def circulation(f,e):
    a=boundary(f)
    return (1,1,-1,-1)[a.index(e)] if e in a else 0


def small(sigma):
    q=rng.normal(size=4)
    q[0]=0
    q*=sigma*rng.uniform()/np.linalg.norm(q)
    q[0]=1
    return su(q)


def test_rotation(signs,labels,which):
    edges={e for f in labels for e in boundary(f)}
    faces={f for e in edges for f in coboundary(e)}
    amp=1/10
    y={e:sum(s*circulation(f,e) for f,s in zip(labels,signs)) for e in edges}
    v={f:sum(circulation(f,e)*a for e,a in y.items()) for f in faces}
    weight=lambda f: -1 if f in labels else 1
    cost=sum(weight(f)*a*a for f,a in v.items())
    change=sum(-weight(f)*(1-cos(amp*a)) for f,a in v.items())
    if which==1:
        require(cost==0 and change<0,cost,change)
        return
    require(cost in (-8,-4), cost,Counter(abs(a) for a in v.values()))
    require(change>.0165,change)
    if which==0:
        require(sum(abs(a)==1 for a in v.values())==26)
        require(sum(abs(a)==2 for a in v.values())==4)
        require(sum(abs(a)==5 for a in v.values())==2)
    else:
        require(sum(abs(a)==1 for a in v.values())==44)
        require(sum(abs(a)==4 for a in v.values())==3)
    # Arbitrary gauge and small errors on every relevant link.
    all_edges={e for f in faces for e in boundary(f)}
    sites={u for x,i in all_edges for u in (x,translate(x,i))}
    for _ in range(5):
        h={x:su(rng.normal(size=4)) for x in sites}
        U={(x,i): h[x]@small(1.e-6)@star(h[translate(x,i)]) for x,i in all_edges}
        W=U.copy()
        for e,a in y.items():
            x,i=e
            W[e]=small(1.e-6)@h[x]@phase(amp*a)@star(h[x])@U[e]
        def signed(Z,f):
            a,b,c,d=[Z[e] for e in boundary(f)]
            return weight(f)*(a@b@star(c)@star(d))[0,0].real
        require(sum(signed(W,f)-signed(U,f) for f in faces)>.016)


def saddle():
    x=(0,0,0,0)
    p=(x,0,1)
    for i in (2,3):
        for j in (-1,1):
            q=(translate(x,i,j),0,1)
            test_rotation((1,1),[p,q],1)
            for a in (0,1):
                for shift in (0,1):
                    v=translate(translate(x,i,min(0,j)),1-a,shift)
                    f=(v,a,i)
                    e,=set(boundary(f))&set(boundary(p))
                    s=circulation(f,e)*circulation(p,e)
                    test_rotation((1,s),[p,f],0)
        test_rotation((1,1,1),[p,(translate(x,i),0,1),(translate(x,i,-1),0,1)],2)
    print("all adjacent and stacked rotations, 90 noisy gauge tests, two-plane foil passed")


def grid(n,m):
    return product(range(0,n+1,m),repeat=4)


def grid_edges(n,m):
    return [(x,i) for x in grid(n,m) for i in range(4) if x[i]<n]


def path(A,x,y,m):
    U=I
    p=x
    for i in range(4):
        while p[i]<y[i]:
            U=U@A[p,i]
            p=translate(p,i,m)
        while p[i]>y[i]:
            p=translate(p,i,-m)
            U=U@star(A[p,i])
    require(p==y)
    return U


def levels(U,n):
    m=1
    out={1:U}
    while m<n:
        A=out[m]
        out[2*m]={(x,i):A[x,i]@A[translate(x,i,m),i] for x,i in grid_edges(n,2*m)}
        m*=2
    return out


def refine(U,n):
    L=levels(U,n)
    h={x:path(L[n],(0,0,0,0),x,n) for x in grid(n,n)}
    def defects(m):
        A=L[m]
        d=max(norm(h[x]@u-h[translate(x,i,m)]) for (x,i),u in A.items())
        e=max(norm(A[x,i]@A[translate(x,i,m),j]-A[x,j]@A[translate(x,j,m),i])
              for x in grid(n,m) for i,j in combinations(range(4),2)
              if x[i]<n and x[j]<n)
        return d,e
    m=n
    d,e=defects(m)
    require(d<3*e+1.e-12)
    while m>1:
        m//=2
        A=L[m]
        H={}
        for x in grid(n,m):
            arms=[(a-m,a+m) if a%(2*m) else (a,) for a in x]
            terms=[h[y]@path(A,y,x,m) for y in product(*arms)]
            mean=sum(terms)/len(terms)
            require(norm(mean)>1.e-5)
            H[x]=mean/norm(mean)
        h=H
        v,e=defects(m)
        require(v<=.5*d+6*e+(4*d+24*e)**2+1.e-12,v,d,e)
        if max(d,e)<=1/1024:
            require(v<=(17/32)*d+8*e+1.e-12)
        d=v
    return h,d


def interpolation():
    for n in (2,4,8):
        H={x:su(rng.normal(size=4)) for x in grid(n,1)}
        U={e:small(1.e-6) for e in grid_edges(n,1)}
        G={(x,i):H[x]@u@star(H[translate(x,i)]) for (x,i),u in U.items()}
        a,d=refine(U,n)
        b,q=refine(G,n)
        require(abs(d-q)<1.e-13)
        require(max(norm(H[(0,0,0,0)]@a[x]@star(H[x])-b[x]) for x in a)<1.e-12)
    # The midpoint between antipodes cannot simply be normalized.
    require(norm(.5*(I+phase(pi)))<1.e-14)
    print("interpolation, all gauge changes and antipodal foil passed")


def rates():
    for t in (1.,1.e-2,1.e-7,1.e-20):
        for N in range(256):
            d=0.
            for k in reversed(range(N+1)):
                e=2.**-18*min(1.,t*2.**(.75*k))
                d=3*e if k==N else (17/32)*d+8*e
                require(d<1/1024)
            require(d<=t)
    for n in (1.,2.,4.,16.,100.):
        require(sum(2.**(4*i)*np.exp(-n*(2.**i-1)) for i in range(50))<25)
    # The rates are not obtained by taking a union over all R^4 sites
    # with the worst, coarsest tail.
    require(np.exp(-10)*1024**4 > 1)
    print("1024 contraction schedules and weighted scale tests passed")


if __name__=="__main__":
    saddle()
    interpolation()
    rates()
