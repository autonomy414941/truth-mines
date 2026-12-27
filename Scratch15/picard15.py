"""Finite boxes for the resultant Fourier identity. Lists all lattices between
p^a O^d and p^-b O^d which are stable under a transposed companion matrix.
No evaluation of Yun polynomials or use of their local functional equation."""
from itertools import product,combinations_with_replacement
from functools import cache
from collections import Counter

def reduce_to_first(v,L):
    v=list(v)
    for i in reversed(range(1,len(L))):
        r,t=divmod(v[i],L[i][i])
        if t:return None
        for j in range(i):v[j]-=r*L[i][j]
    return v[0]
def boxes(p,d,a,b):
    def gen(L):
        i=len(L)
        if i==d:
            yield L;return
        for col in product(*(range(V[j]) for j in range(i))):
            m=col+(V[i],)
            M=L+[m]
            c=reduce_to_first([0]*i+[P],M)
            if c!=None and c%V[0]==0:
                yield from gen(M)
    P=p**(a+b)
    for hh in combinations_with_replacement(range(a+b+1),d):
        V=[p**h for h in hh[::-1]]
        for L in gen([(V[0],)]):
            match=[reduce_to_first(((0,)+v+(0,)*d)[:d],L) for v in L]
            if None not in match:
                yield L,match,sum(hh)-d*b
def dot(f,v):
    return sum(u*w for u,w in zip(f,v))
def phase(f,h):
    if h==0:return f[0]
    return f[0]+sum((i+1)**h*f[i] for i in range(1,len(f)))+sum(
            (i+2)*x**(h+1) for i,x in enumerate(f))+f[0]*f[-1]
def check(p,d,a,b,marks,j,h=0):
    P=p**(a+b)
    assert j<=a+b
    H=p**j
    if h:assert j>=2
    # independent polynomial data: g monic of degree <=d, coefficients high first
    M=[(tuple(([0]*(d+1-len(g))+list(g))[1:]),int(len(g)==d+1)) for g in marks]
    if h:assert all(not max(c%p for c in g) for g,m in M if m)
    F=list(product(range(0,P,p if h else 1),repeat=d))
    hit=0;n=0;surv=0;nonconstant=0
    for L,match,w in boxes(p,d,a,b):
        n+=1
        A=[Counter() for _ in M]
        for f in F:
            if any((dot(f,v)-g)%L[0][0] for v,g in zip(L,match)):continue
            hit+=1
            for i,(G,m) in enumerate(M):
                if all((dot(G,v)-m*dot(f,v))%p**b==0 for v in L):
                    A[i][phase(f,h)%H]+=1
        for (G,m),c in zip(M,A):
            # Direct test of every primitive conductor-j Fourier coefficient.
            e=0
            if m and L[0][0]*H<=p**b and all((dot(G,v)-g)%L[0][0]==0 for v,g in zip(L,match)):
                e=P**d*p**w if w>=0 else P**d//p**(-w)
            if e:surv+=1
            if len(c)>1:nonconstant+=1
            c[phase(G,h)%H]-=e
            assert all(c[v]==c[(v+H//p)%H] for v in range(H)),(p,d,a,b,j,h,L,G,m,w,c)
    print(p,d,a,b,j,h,n,hit,surv,nonconstant,'passed',flush=True)
    return n*len(M)
if __name__=='__main__':
    total=0
    for p,d,a,b,j in [(2,2,1,3,2),(3,2,1,2,1),(5,2,1,2,1),(2,3,1,3,2),(3,3,1,2,1),(2,4,1,2,1),(2,5,0,2,1)]:
        G=lambda k,g:(1,)+(0,)*(k-1)+(g,)
        L=[(1,),(1,0),G(d-1,0),G(d-1,1),G(d,0),G(d,p),G(d,p*p)]
        total+=check(p,d,a,b,L+[G(d,1),G(d,2),tuple(1 for i in range(d+1))],j)
        total+=check(p,d,a,b,L,max(2,j),1)
        if b>=3:total+=check(p,d,a,b,L,3,2)
    print(total,'box-mark pairs')
