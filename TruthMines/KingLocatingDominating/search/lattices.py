import math, itertools
def norm(p,q): return p*p+p*q+q*q
def minnorm(b1,b2):
    best=10**9
    for i in range(-12,13):
        for j in range(-12,13):
            if i==0 and j==0: continue
            p=i*b1[0]+j*b2[0]; q=i*b1[1]+j*b2[1]
            best=min(best,norm(p,q))
    return best
def hnf_pq(vs):
    # vs: generators in pq coords of a full-rank lattice; return HNF (alpha,beta,delta): rows (alpha,0),(beta,delta)
    (p1,q1),(p2,q2)=vs
    det=abs(p1*q2-p2*q1)
    g=math.gcd(q1,q2)
    # find combo with q=g
    def eg(a,b):
        if b==0: return (a,1,0) if a>=0 else (-a,-1,0)
        g,s,t=eg(b,a%b); return g,t,s-(a//b)*t
    gg,s,t=eg(q1,q2)
    w=(s*p1+t*p2, s*q1+t*q2)
    if w[1]<0: w=(-w[0],-w[1])
    delta=w[1]; alpha=det//delta; beta=w[0]%alpha
    return (alpha,beta,delta)
G=[]
def rot(v): p,q=v; return (-q,p+q)
def refl(v): p,q=v; return (q,p)
def images(alpha,beta,delta):
    b1=(alpha,0); b2=(beta,delta)
    out=[]
    for r in range(6):
        for f in (False,True):
            v1,v2=b1,b2
            if f: v1,v2=refl(v1),refl(v2)
            for _ in range(r): v1,v2=rot(v1),rot(v2)
            out.append(hnf_pq((v1,v2)))
    return out
def canon(alpha,beta,delta): return min(images(alpha,beta,delta))
def enum(n):
    seen=set()
    for alpha in range(1,n+1):
        if n%alpha: continue
        delta=n//alpha
        for beta in range(alpha):
            c=canon(alpha,beta,delta)
            if c in seen: continue
            seen.add(c)
            yield c
def to_brick(alpha,beta,delta):
    # e1=(2,0), e2=(1,1) in brick; u=alpha e1=(2alpha,0); w=beta e1+delta e2=(2beta+delta,delta)
    return (2*alpha, (2*beta+delta)%(2*alpha), delta)
