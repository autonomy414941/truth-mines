"""Rational checks of the masked one-link variance and exact integrated cutoff."""
from fractions import Fraction as R
from collections import defaultdict
from math import prod
from itertools import product

def bit(n):return list(product((0,1),repeat=n))
def dist(S,x,y):
    return tuple(a if k else b for k,a,b in zip(S,x,y))
def project(p,obs,key):
    z=defaultdict(R); v=defaultdict(R)
    for x,c in p.items():
        z[key(x)]+=c
        v[key(x)]+=c*obs[x]
    return {x:v[key(x)]/z[key(x)] for x in p}
def flip(s,i,a):return s[:i]+(a,)+s[i+1:]
def cut(s,i):return s[:i]+s[i+1:]
def mass_int(s,u,e):
    c=[R(1)]
    for k,v in zip(s,u):
        a,b=(v,1) if k else (1-v,-1)
        c=[x*a+y*b for x,y in zip(c+[0],[0]+c)]
    return sum(z*e**(i+1)/(i+1) for i,z in enumerate(c))
def test(n,e):
    X=bit(n); state=list(product(X,X));edges=[R(i+2) for i in range(n)]
    def a(x):return 1+int(sum(x)>=2)+3*int(x[0]==x[1])+2*prod(x)
    raw={(x,y):R(a(x)*a(y))*prod(r if h==j else 1 for r,h,j in zip(edges,x,y))
         for x,y in state}
    f={(x,y):R(sum(x)-x[-1]-4*prod(x)+2*x[0]*x[1]+3*x[-1]) for x,y in state}
    def dot(g,h):return sum(g[z]*h[z]*raw[z] for z in state)
    A={};V={};masks={}
    for s in X:
        z={b:dist(s,*b) for b in state}
        u=project(raw,f,z.get)
        A[s]=dot(u,u)
        for i in range(n):
            h=project(raw,u,lambda b:cut(z[b],i))
            masks[s,i]=h
            V[s,i]=dot(u,u)-dot(h,h)
    kap=R(1,max(edges)**2);d=kap*(2-kap)
    for s,i in product(X,range(n)):
        lo,hi=flip(s,i,0),flip(s,i,1)
        assert masks[lo,i]==masks[hi,i]
        assert d*V[s,i]<=A[hi]-A[lo]<=V[hi,i]
        assert V[hi,i]-V[lo,i]==A[hi]-A[lo]
    for pat in X:
        u=[(1-e)*i for i in pat]
        m={s:mass_int(s,u,e) for s in X}
        assert sum(m.values())==e
        def mean(t):
            return sum(A[s]*prod(t+v if k else 1-t-v for k,v in zip(s,u)) for s in X)
        delta=mean(e)-mean(0)
        assert delta==sum(m[s]*(A[flip(s,i,1)]-A[flip(s,i,0)]) for s,i in product(X,range(n)))
        D=sum(m[s]*V[s,i] for s,i in product(X,range(n)))
        assert d*D<=delta<=A[X[-1]]-A[X[0]]
    return len(X),len(X)*n
if __name__=="__main__":
    print([test(n,R(j,4)) for n in range(2,5) for j in range(1,5)])
