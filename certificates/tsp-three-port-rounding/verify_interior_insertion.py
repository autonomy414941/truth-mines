"""Exact active-set and transfer verification for internal-slot insertion."""
from fractions import Fraction as F
from itertools import combinations, product

R=list(product(range(3),repeat=2))
D=[[1]*9,[u for u,v in R],[v for u,v in R],[(u+v)%2 for u,v in R]]
data=[[1,[1,2,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0]],[1,[1,0,0,2,0,0,0,0,0],[1,0,0,1,0,0,0,0,0]],[1,[0,1,0,2,0,0,0,0,0],[0,1,0,1,0,0,0,0,0]],[1,[0,2,0,1,0,0,0,0,0],[0,1,0,1,0,0,0,0,0]],[1,[0,2,0,0,0,0,1,0,0],[0,1,0,0,0,0,1,0,0]],[1,[0,0,1,2,0,0,0,0,0],[0,0,1,1,0,0,0,0,0]],[1,[1,1,0,0,0,0,0,1,0],[1,0,0,0,0,0,0,1,0]],[1,[1,0,0,1,0,1,0,0,0],[1,0,0,0,0,1,0,0,0]],[1,[0,1,0,1,1,0,0,0,0],[0,1,0,1,0,0,0,0,0]],[2,[0,2,0,3,0,1,0,0,0],[0,1,0,2,0,1,0,0,0]],[2,[0,3,0,2,0,0,0,1,0],[0,1,0,2,0,0,0,1,0]],[3,[0,4,0,4,0,0,0,0,1],[0,2,0,3,0,0,0,0,1]],[2,[1,2,0,2,0,0,0,0,1],[1,1,0,1,0,0,0,0,1]]]

def square(A,b):
    n=len(A)
    A=[[F(t) for t in r]+[F(v)] for r,v in zip(A,b)]
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:return None
        A[j],A[i]=A[i],A[j]
        h=A[j][j]
        A[j]=[t/h for t in A[j]]
        for i in range(n):
            if i!=j:
                h=A[i][j]
                A[i]=[a-h*b for a,b in zip(A[i],A[j])]
    return [r[-1] for r in A]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

X=set()
for k in range(1,5):
    for J in combinations(range(9),k):
        for S in combinations(range(1,4),k-1):
            T=(0,)+S
            v=square([[D[i][j] for j in J] for i in T],[3]+[2]*(k-1))
            if v is None or any(w<=0 for w in v):continue
            h=[F(0)]*9
            for j,w in zip(J,v):h[j]=w
            if dot(D[1],h)<=2 and dot(D[2],h)<=2 and dot(D[3],h)>=2:
                X.add(tuple(h))
Y=set()
for n,a,b in data:
    h=tuple(F(v,n) for v in a);f=tuple(F(v,n) for v in b)
    if h in Y or any(x<0 or x>y for x,y in zip(f,h)):raise ValueError('invalid masses')
    if f[0]!=h[0] or f[4]!=0 or sum(f)<2:raise ValueError('toggle requirement')
    for i in (0,1):
        if sum(r[i]*(a-b)+(1-r[i]%2)*b for r,a,b in zip(R,h,f))>2:
            raise ValueError('inner load')
    Y.add(h)
if X!=Y or len(Y)!=13:raise ValueError('coverage')

G=[(0,1),(1,2),(2,3),(3,4),(1,3)]
for u,v in R:
    for toggle in [0,1]:
        if toggle and (u,v)==(1,1) or not toggle and (u,v)==(0,0):continue
        q=(u,1-u%2,1-v%2,v,1) if toggle else (u,u,v,v,2)
        d=[sum(w for e,w in zip(G,q) if i in e) for i in range(5)]
        if [d[0],d[4]]!=[u,v] or d[1]%2 or d[3]%2 or (d[2]-u-v)%2:
            raise ValueError('boundary parity')
        S={2}
        for _ in range(5):
            for e,w in zip(G,q):
                if w and S.intersection(e):S.update(e)
        if S!={1,2,3}|({0} if u else set())|({4} if v else set()):
            raise ValueError('boundary connectivity')
print('PASS internal insertion at all 13 exact mass-polytope vertices')
