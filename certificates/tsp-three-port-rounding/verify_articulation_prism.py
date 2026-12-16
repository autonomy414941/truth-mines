"""Exact articulation-chain checks with triangle, quadrilateral, and diamond blocks."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from sys import argv

def path(*V):
    return [tuple(sorted(e)) for e in zip(V,V[1:])]

END=({1:path(0,2,1),2:path(0,1,2)},
     {4:path(3,5,6,4),5:path(3,4,6,5)})
INNER=[path(0,7,8,3),path(0,8,7,3)]
G={1:F(1,3),2:F(1,6),4:F(1,5),5:F(3,10)}
W=Counter()
for D in END:
    for i,P in D.items():
        for e in P:
            W[e]+=G[i]
for P in INNER:
    for e in P:
        W[e]+=F(1,4)

def check(mu,nu,force_same=False):
    L=(1,2); R=(4,5)
    A=sum(mu[i] for i in L)
    B=sum(nu[i] for i in L)
    x=(A+B-F(2,3))/2 if not force_same else min(A,B)
    ends={(0,0):x,(0,1):A-x,(1,0):B-x,(1,1):1-A-B+x}
    J=Counter()
    for (a,b),t in ends.items():
        X,Y=(L,R)[a],(L,R)[b]
        for i,j in product(X,Y):
            J[i,j]+=t*mu[i]*nu[j]/(sum(mu[u] for u in X)*sum(nu[v] for v in Y))
    for i in G:
        if sum(p for (a,b),p in J.items() if i==a)!=mu[i] or sum(p for (a,b),p in J.items() if i==b)!=nu[i]:
            raise ValueError('bad exterior marginals')
    D=[]
    for a,S in enumerate((L,R)):
        z=ends[1-a,1-a]
        C={i:F(8,3)*G[i]-mu[i]-nu[i] for i in S}
        total=sum(C.values())
        if z and total<2*z:
            raise ValueError('insufficient zero-incidence budget')
        D.append({i:C[i]/total for i in S} if z else {S[0]:F(1)})
    H=Counter()
    for (i,j),p in J.items():
        if not p:continue
        a,b=int(i in R),int(j in R)
        choices=[]
        for s in range(2):
            X=[x for x in (i,j) if x in END[s]]
            if X:
                choices.append([(F(1),sum((END[s][x] for x in X),[]))])
            else:
                choices.append([(q,END[s][x]*2) for x,q in D[s].items()])
        for P,(u,A0),(v,B0) in product(INNER,*choices):
            edges=P*(1+(a==b))+A0+B0
            deg=Counter(x for e in edges for x in e)
            if {x for x,c in deg.items() if c%2}!=({i}^{j}):
                raise ValueError('wrong projected parity')
            reach={0}
            for _ in range(9):
                for e in edges:
                    if reach.intersection(e):
                        reach.update(e)
            if len(reach)!=9:
                raise ValueError('projection disconnected')
            for e in edges:
                H[e]+=p*u*v/2
    if any(c>F(8,3)*W[e] for e,c in H.items()):
        raise ValueError('projected edge budget')

mu={1:F(4,9),2:F(2,9),4:F(2,15),5:F(1,5)}
nu={1:F(2,9),2:F(1,9),4:F(4,15),5:F(2,5)}
if argv[1:]==['--test-same-end']:
    check(mu,mu,True)
    raise SystemExit(0)
if argv[1:]:
    raise SystemExit('unknown argument')
for a,b in [(mu,mu),(nu,nu),(mu,nu),(G,G)]:
    check(a,b)

# Independent integer Stoer-Wagner replay on the entire assembled host.
N=19
A=[[0]*N for _ in range(N)]
def add(a,b,w):
    q=60*w
    if q!=int(q):raise ValueError('scaling')
    A[a][b]+=int(q)
    A[b][a]+=int(q)
for (a,b),w in W.items():
    add(a,b,w)
    add(a+9,b+9,w)
for i in range(9):
    add(i,i+9,1)
    if i in G:
        add(i,18,G[i])
        add(i+9,18,G[i])
if any(sum(row)!=120 for row in A):
    raise ValueError('fractional degree')
V=list(range(N))
best=10**9
while len(V)>1:
    S=set()
    C=[0]*N
    last=None
    for phase in range(len(V)):
        v=max((x for x in V if x not in S),key=C.__getitem__)
        if phase==len(V)-1:
            best=min(best,C[v])
            for u in V:
                if u not in (v,last):
                    A[u][last]=A[last][u]=A[u][last]+A[u][v]
            V.remove(v)
            break
        S.add(v)
        for u in V:
            if u not in S:
                C[u]+=A[v][u]
        last=v
if best!=120:
    raise ValueError('fractional host minimum cut')
print('PASS exact articulation-chain recoupling and mincut, including a diamond internal block')
