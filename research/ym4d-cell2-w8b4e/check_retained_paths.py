"""Loads and support sums for the retained planar winding line."""
from collections import Counter
from fractions import Fraction as F
from math import log2,sqrt,exp,prod
from random import Random


def need(ok,*data):
    if not ok:
        raise ArithmeticError(data)


def halves(w,ell,a):
    # Left half and straight middle only. For each current turn it
    # suffices to marginalize the height at each visited edge.
    costs=Counter()
    s=w//2
    for z in range(w):
        costs[0,a,0]+=1
        t=1
        while t<s:
            x=a if t==1 else ((s-t)*a+t*z)//s
            y=((s-2*t)*a+2*t*z)//s
            need(abs(x-y)<=4*t)
            for r in range(t):
                costs[t+r,x,0]+=F(t-1-r,t)
                costs[t+r,y,0]+=F(r+1,t)
                for j in range(min(x,y),max(x,y)):
                    costs[t+r,j,1]+=F(1,t)
            t*=2
        for r in range(s,ell-s):
            costs[r,z,0]+=1
    return {e:v/w if isinstance(v,F) else F(v,w) for e,v in costs.items()}


def loads():
    tested=0
    record=0
    for w in (4,8,16,32,64):
        for n in (w,w+1,3*w//2,2*w):
            marg=Counter()
            for a in range(w):
                law=halves(w,n,a)
                need(sum(x for e,x in law.items() if not e[2])==n-w//2)
                need(sum(q*q for q in law.values())<=24*(1+log2(w)))
                marg.update(law)
                tested+=1
            # marg is w times the mean over the initial endpoint.
            need(max(marg.values())<=12)
            record=max(record,max(marg.values()))
    print(tested,"exact one-sided fan loads, maximum w times averaged load",float(record))
    # A single-turn interpolant with independent uniform ends keeps small
    # mean loads but has linear worst-end cost when both ends coincide.
    w=4096
    need(w>200*(1+log2(w)))


def divisions():
    rng=Random(724336)
    total=0
    for _ in range(1024):
        m=1<<rng.randint(6,24)
        ell=rng.randint(m,2*m-1)
        depth=rng.randint(1,int(log2(m))-2)
        for j in range(depth+1):
            k=rng.randrange(1<<j)
            n=((k+1)*ell>>j)-(k*ell>>j)
            w=m>>j
            need(w<=n<=2*w)
            s=w//2
            t=1
            turns=[]
            cost=0
            while t<s:
                v=rng.randrange(t,2*t)
                turns.append(v)
                cost+=sqrt(4*t)
                t*=2
            need(cost<6*sqrt(w))
            loc=turns+[n-v for v in reversed(turns)]
            need(loc==sorted(set(loc)) and 0<loc[0] and loc[-1]<n)
            total+=1
    print(total,"subdivisions, strict interior turns and sorting budgets passed")


def supports():
    # Sum over separated singletons and nonsingleton runs. No cost of
    # order M^a is allowed for a connected set of a consecutive cells.
    total=0
    for M in range(6,18):
        groups=Counter()
        for mask in range(1,1<<M):
            ids=[i for i in range(M) if (mask>>i)&1]
            near=set()
            for i in range(len(ids)):
                u,v=ids[i-1],ids[i]
                if v!=u and (v-u)%M<=3:
                    near.update((u,v))
            groups[len(ids)-len(near),len(near)]+=1
            total+=1
        b=240.*M
        a=1/b
        c=b**(-.8)
        val=sum(s*a**x*c**y for (x,y),s in groups.items())
        upper=exp(M*(a+3*c*c/(1-3*c)))-1
        need(val<=upper, M,val,upper)
    # Fallback correlations must be controlled beyond the one-point law.
    # A global all-deep event of probability b^-100 makes a crude bound
    # exp((log b)^3) diverge in expectation.
    h=32.
    need(h**3-100*h>1000)
    print(total,"cycle supports and perfectly correlated deep-event foil passed")


def tail():
    # Exponential depth probability beats growth C^(1+d)^2. Generic
    # exponential decay in d alone would fail even a simple moment.
    for a in (.001,.1,1.):
        for k in (1.,10.,100.):
            def power(d):
                return k*(d+1)**2-a*2**d
            need(power(50)<-1000)
            need(all(power(d+1)<=power(d)-1 for d in range(50,100)))
            need(100**2*k-a*100>100)
    print("depth-weight comparisons passed")


if __name__=="__main__":
    loads()
    divisions()
    supports()
    tail()
