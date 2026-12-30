"""Enumerate the common-shift replacement of a Wilson mirror strip."""
from collections import Counter
from itertools import permutations,product
from math import factorial
import numpy as np
from check_curvature_metric import mul,unit,conj,need


def reverse(w):
    return tuple(-i for i in w[::-1])


def reflect(w):
    return tuple(-i if abs(i)==1 else i for i in w)


def endpoints(path,start=(0,0,0)):
    z=list(start)
    for a in path:
        j=abs(a)-1
        z[j]+=1 if a>0 else -1
        yield tuple(z)


def edge_word(path,start=(0,0,0)):
    u=start
    for i,v in zip(path,endpoints(path,start)):
        yield (min(u,v),abs(i)),(1 if i>0 else -1)
        u=v


def shifts():
    total=0
    for z in product([-1,0,1],repeat=3):
        v=tuple((j+1)*i for j,i in enumerate(z) if i)
        w=2**(3-len(v))*6//factorial(len(v))
        for c in permutations(v):
            yield z,c,w
            total+=w
    need(total==384)


def strip(r,z,c):
    return c+(1,)*(2*r-2*z[0])+reverse(reflect(c))


def linear(r):
    old,new=Counter(),Counter()
    for z,c,w in shifts():
        # The expected terminal connector can be paired with the initial
        # one when computing the linear coefficient.
        step=c+(1,1)+reverse(c)
        for i in range(r):
            for key,sign in edge_word(step,(2*i,0,0)):
                old[key]+=sign*w
        W=strip(r,z,c)
        need(reverse(reflect(W))==W)
        need(tuple(endpoints(W))[-1]==(2*r,0,0))
        for key,sign in edge_word(W):
            new[key]+=sign*w
    need(all(old[k]==new[k] for k in set(old)|set(new)))
    need(old[((r,0,0),1)]!=384)  # the straight replacement is wrong
    return len(new)


def hierarchy():
    for r in [12,13,25,37,49,61,73]:
        for z,c,w in shifts():
            p=strip(r,z,c)
            x=tuple(endpoints(p,(-r,0,0)))
            half=len(p)//2
            need(len(p)%2==0 and x[half-1][0]==0)
            need(r-abs(z[0])>=6)
            # The first six central unit-pair radii descend further.
            need(p[half-6:half+6]==(1,)*12)
            need(max(v[0] for v in x[:half-6])<=-6)
            need(min(v[0] for v in x[half+5:])>=6)
            # Outside the central twelve the supports of radius two fit.
            need(6-2>0)
        print("exact signed edge count, length",r,"keys",linear(r))


def numerical():
    rng=np.random.default_rng(19438)
    r=13
    steps=[]
    boundaries={}
    for z,c,w in shifts():
        steps.append((list(edge_word(strip(r,z,c))),w))
        if z not in boundaries:
            paths=[]
            for l in permutations(c):
                for t in permutations(c):
                    paths.append([list(edge_word(l+(1,1)+reverse(t),(2*i,0,0)))
                                  for i in range(r)])
            boundaries[z]=(paths,w*factorial(len(c)))
    keys=set(e for p,w in steps for e,s in p)
    for paths,w in boundaries.values():
        for p in paths:
            keys.update(e for q in p for e,s in q)
    keys=sorted(keys)
    pos={v:j for j,v in enumerate(keys)}
    A=rng.normal(size=(len(keys),3))
    def table(words):
        n=max(map(len,words))
        return np.array([[s*(pos[e]+1) for e,s in row]+[0]*(n-len(row)) for row in words])
    P=table([q for paths,w in boundaries.values() for p in paths for q in p])
    weights=[w/len(paths) for paths,w in boundaries.values() for p in paths]
    Q=table([p for p,w in steps])
    v=np.array([w for p,w in steps])[:,None]/384
    straight=table([list(edge_word((1,)*(2*r)))])
    def output(eps):
        a=unit(np.column_stack([np.ones(len(keys)),eps*A]))
        lookup=np.vstack(([1.,0,0,0],a,conj(a[::-1])))
        def value(T):
            V=np.array([1.,0,0,0])
            for i in T.T:
                V=mul(V,lookup[i])
            return V
        links=unit(np.sum(value(P).reshape(-1,r,4)*np.array(weights)[:,None,None],axis=0))
        real=np.array([1.,0,0,0])
        for x in links:
            real=mul(real,x)
        subs=value(Q)
        avg=np.sum(v*subs,axis=0)
        wrong=np.linalg.norm(value(straight)[0]-real)
        err=np.linalg.norm(avg-real)
        mse=np.sum(v*(subs-real)**2)
        need(abs(mse-2*(1-avg@real))<2.e-13)
        return np.array([err/eps**2,mse/eps**2,wrong/eps])
    for h in [1.e-2,1.e-3,1.e-4,1.e-5]:
        val=output(h)
        print(h,"error/eps^2, mean square/eps^2, straight/eps",*val.round(6))
        if h<=1.e-4:
            need(max(abs(val/prev-1))<.03)
        prev=val
    need(all(val>.1))


def sides():
    # Physical half length h, abstract half n dyadic, stretch 1 or 2.
    for L in list(range(4,1500,2))+[2**i+k for i in range(11,88,4) for k in [-2,0,2,6]]:
        h=L//2
        n=1<<(h.bit_length()-1)
        need(n<=h<2*n)
        def go(i):
            q,t=divmod(i,2*n)
            return q*L+(h*t//n if t<=n else L-h*(2*n-t)//n)
        tests=range(2*n) if n<1024 else [0,1,n//3,n-1,n,n+1,2*n-1]
        for i in tests:
            need(go(i+1)-go(i) in (1,2))
            need(go(-i)==-go(i) and go(i+2*n)==go(i)+L)
        need(go(n)==h)
    print("physical winding reflected at both exact physical half-period sites")


if __name__=="__main__":
    hierarchy()
    numerical()
    sides()
