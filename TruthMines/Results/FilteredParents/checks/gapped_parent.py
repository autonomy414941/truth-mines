"""Finite tests for the gapped parent argument. Requires numpy and scipy.

Inputs include genuinely noncommuting frustration-free chains and an
arbitrary Clifford with an entangled discarded register. No claim that
these finite checks settle an asymptotic assertion.
"""
from itertools import product,combinations
from functools import reduce
from math import sqrt, comb, factorial
from collections import Counter
import numpy as np
from scipy.linalg import eigh, norm

rng = np.random.default_rng(262615)
C = Counter()
peak = Counter()
I = np.eye(2, dtype=complex)
X = I[::-1]
Z = np.diag([1,-1])
Y = 1j * X @ Z
ps = np.array([I,X,Y,Z])
H = (X+Z)/sqrt(2)
S = np.diag([1,1j])
CX = np.eye(4)[[0,1,3,2]]

def tensor(xs):
    return reduce(np.kron, xs, np.ones((1,1),complex))

def haar(d):
    a,b=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))
    return a * b.diagonal()/abs(b.diagonal())

def gate(a,n,idx):
    q=list(idx)+[i for i in range(n) if i not in idx]
    perm=[q.index(i) for i in range(n)]
    t=np.kron(a,np.eye(2**(n-len(idx))))
    return t.reshape([2]*2*n).transpose(perm+[i+n for i in perm]).reshape([2**n]*2)

def cliff(n):
    c=np.eye(2**n)
    for _ in range(5*n):
        i,j=rng.permutation(n)[:2]
        c=gate(CX,n,[i,j])@gate(S if rng.random()<.5 else H,n,[j])@c
    return c

def basis(n):
    return [tensor(ps[i] for i in x) for x in product(range(4),repeat=n)]

def expect(v,A):
    return (v.conj()@A@v).real

def ok(name,a,b,eps=4e-7):
    assert a <= b + eps * (abs(a)+abs(b)+1), (name,a,b)
    C[name]+=1
    if b>1e-9:
        peak[name]=max(peak[name],float(a/b))

def check(name,a,b,eps=3e-8):
    err=np.max(np.abs(a-b))
    assert err<=eps,(name,err)
    C[name]+=1

def make(n):
    # Invertible, nonunitary diagonal filter on a graph state.
    # Null vector on a site depends on its two neighbors only.
    a=rng.uniform(.57,1.63,size=(n,2))
    strings=list(product(range(2),repeat=n))
    v=np.array([np.prod([a[i,x[i]]*(-1)**(x[i]*x[i-1]) for i in range(n)]) for x in strings])
    v=v/norm(v)
    terms=[]
    supp=[]
    for i in range(n):
        idx=[(i-1)%n,i,(i+1)%n]
        loc=np.zeros((8,8),complex)
        for l,r in product(range(2),repeat=2):
            vec=np.array([a[i,0],a[i,1]*(-1)**(l+r)])
            sub=np.eye(2)-np.outer(vec,vec)/(vec@vec)
            loc+=rng.uniform(.5,1)*tensor((np.diag(I[l]),sub,np.diag(I[r])))
        terms.append(gate(loc,n,idx))
        supp.append(set(idx))
    u=tensor(haar(2) for _ in range(n))
    terms=[u@a@u.conj().T for a in terms]
    v=u@v
    vals=eigh(sum(terms),eigvals_only=True)
    check("FF",sum(terms)@v,0)
    assert vals[1]>1e-5 and max(norm(a@b-b@a,2) for a,b in combinations(terms,2))>1e-4
    g=max(sum(bool(a&b) for b in supp) for a in supp)
    return v,terms,supp,g,vals[1]

def score(v,terms,g,gap,Q,partial):
    w=Q@v
    p=np.maximum([expect(v,a) for a in partial],0)
    q=np.maximum([expect(w,a) for a in partial],0)
    y=np.divide(p-q,p+q,out=np.zeros_like(p),where=p+q>1.e-13)
    A=sum(y[i]*a for i,a in enumerate(partial))
    for x,r in [(v,p),(w,q)]:
        aux=A@x-expect(x,A)*x
        ok("variance",gap*norm(aux)**2,g*g*sum(r*y*y))
    beta=abs(v.conj()@w)
    T=sum((p-q)*y)
    ok("overlap",gap*(T*beta)**2,2*g*g*T)
    return (np.sqrt(p)-np.sqrt(q))**2

def verify(n,b):
    v,terms,supp,g,gap=make(n)
    N=2**n
    d=2**b
    cc=cliff(n)
    frame=basis(b)
    uut=cc.conj().T
    group=[uut@np.kron(p,np.eye(N//d))@cc for p in frame]
    gens=[group[4**i*j] for i in range(b) for j in (1,3)]
    for _ in range(15):
        # Select legal prefixes separately for each local test.
        chosen=[rng.permutation(len(gens))[:rng.integers(1,len(gens)+1)] for _ in terms]
        partial=terms.copy()
        diff=np.zeros(n)
        for k,Q in enumerate(gens):
            use=[k in l for l in chosen]
            sc=score(v,terms,g,gap,Q,partial)
            diff+=sc*use
            partial=[Q@a@Q if flag else a for a,flag in zip(partial,use)]
        for i,l in enumerate(chosen):
            ok("selected prefixes",expect(v,partial[i]),len(l)*diff[i])
    for j,U in enumerate(group[:12]):
        B=[U@a@U for a in terms]
        mu=expect(v,sum(B))
        for size in (1,2):
            for sub in combinations(range(n),size):
                if size==2 and supp[sub[0]]&supp[sub[1]]:
                    continue
                A=sum(B[i] for i in sub)
                mom=np.array([expect(v,np.linalg.matrix_power(A,k)) for k in range(9)])
                for k in range(1,5):
                    ok("independent moment",mom[2*k],(mu+g*g*k*k/gap)*mom[2*k-1])
    # Check the endpoints for products of noncommuting local effects.
    p=cc@v
    tw=np.kron(np.eye(d)/d,p.reshape(d,-1).T@p.reshape(d,-1).conj())
    TT=[cc@a@uut for a in terms]
    f=haar(d)
    L=2
    proj=np.kron(f[:,:L]@f[:,:L].conj().T,np.eye(N//d))
    theta=proj@p
    prob=norm(theta)**2
    theta/=sqrt(prob)
    shifts=[np.kron(f[:,:L]@r@f[:,:L].conj().T,np.eye(N//d)) for r in ps]
    sig=sum(np.outer(u@theta,(u@theta).conj()) for u in shifts)/4
    gapQ=max(norm(f[:,:L].conj().T@r@f[:,:L],2) for r in frame[1:])
    for t in range(1,5):
        upper=Counter()
        for seq in product(range(n),repeat=t):
            # For longer lists thin the expensive matrix calculation only.
            comps=[{a} for a in range(t)]
            for i,j in combinations(range(t),2):
                if supp[seq[i]]&supp[seq[j]]:
                    u=next(a for a in comps if i in a)
                    w=next(a for a in comps if j in a)
                    if u!=w:
                        comps.remove(w)
                        u.update(w)
            first=[seq[min(a)] for a in comps]
            last=[seq[max(a)] for a in comps]
            upper[len(comps)]+=1
            if t>=3 and rng.random()>.07: continue
            def prod(ix):
                return reduce(np.matmul,[TT[i] for i in ix])
            Y=prod(seq)
            D=(prod(first)+prod(last))/2
            for z in (1,1j):
                X=(z*Y+(z*Y).conj().T)/2
                for sign in [-1,1]:
                    ok("endpoint domination",-eigh(D+sign*X,eigvals_only=True)[0],0)
            D0=np.trace(D.reshape(d,N//d,d,N//d),axis1=0,axis2=2)/d
            for r in frame:
                Yz=np.trace((np.kron(r,np.eye(N//d))@Y).reshape(d,N//d,d,N//d),
                            axis1=0,axis2=2)/d
                for z in (1,1j):
                    X=(z*Yz+(z*Yz).conj().T)/2
                    for sign in [-1,1]:
                        ok("partial coefficient",-eigh(D0+sign*X,eigvals_only=True)[0],0)
            cost=np.trace(D@tw).real
            ok("exterior comparison",abs(np.trace(Y@sig)-theta.conj()@Y@theta),
                4*d*d*gapQ*cost/prob)
        for h,count in upper.items():
            roots=sum(all(not(supp[i]&supp[j]) for i,j in combinations(a,2))
                      for a in product(range(n),repeat=h))
            ok("forest count",count,comb(t,h)*(g*t)**(t-h)*roots)
    ok("logical atom",expect(p,sig),1/L)
    C["parents"]+=1

for n,b in [(4,2),(5,2),(6,2),(6,3)]:
    for _ in range(2):
        verify(n,b)

# Polynomial propagation constants, including the endpoint of each step.
for m in [16,64,256,1024]:
    for j in range(m//4+1):
        # Bounds divided by 2^(-m/4).
        from fractions import Fraction as R
        v=R(4,3)**(j+1)*R(2)**(-m+m//4)+R(2)**(m-2*(m-j)+m//4)
        assert v<=1
        C["analytic shift"]+=1
print(sorted(C.items()))
print("peak ratios",sorted((k,round(v,5)) for k,v in peak.items()))
