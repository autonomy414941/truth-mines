from itertools import product
from fractions import Fraction as F
from pathlib import Path
import json,sys


def ck(q,m):
    if not q:raise ValueError(m)


def partitions():
    # Select equality relations over the three occurrences by
    # all integer labels and normalize blocks by least index.
    R=set()
    for labels in product(range(3),repeat=3):
        P=tuple(sorted(tuple(i for i in range(3) if labels[i]==j)
                       for j in set(labels)))
        R.add(P)
    return R


def profiles():
    return {(P,(0,)*len(P),m) for P in partitions() for m in range(1<<len(P))}


def make_graph(A,B,c):
    E=[];X=[];M=set();ports=[];N=0
    for P,flags,mask in (A,B):
        r=len(P)
        p={}
        order=[]
        for i,C in enumerate(P):
            vertices=[N+2*i,N+2*i+1]
            # The second occurrence of the same winding-two mark,
            # if any, goes in the opposite direction. The sole
            # simple occurrence is independently matched by c.
            for j in C:
                p[j]=vertices[::-1] if j==1 and 0 in C else vertices[:]
            order+=vertices[::-1] if (mask>>i)&1 else vertices
        for i in range(2*r):
            X.append(F(1) if i%2 else 1-sum(F(1,2) if j==2 else F(1,4) for j in P[i//2]))
            if i%2:M.add(len(E))
            E.append((order[i],order[(i+1)%(2*r)]))
        N+=2*r;ports.append(p)
    L,R=ports
    for j in range(2):
        E.append((L[j][0],R[j][1]))
        E.append((R[j][0],L[1-j][1]))
        X.extend([F(1,4),F(1,4)])
    E.extend([(R[2][0],L[2][c]),(R[2][1],L[2][1-c])])
    X.extend([F(1,2),F(1,2)])
    return E,X,M,N


def span(N,edges):
    A=[set() for _ in range(N)]
    for u,v in edges:
        A[u].add(v);A[v].add(u)
    Q=[0];V={0}
    for v in Q:
        for u in A[v]-V:V.add(u);Q.append(u)
    return len(V)==N


p=Path(__file__).with_name('tsp-one-long-bundle-collide-open-strong.json')
D=json.loads(p.read_text())
seen=set();P=profiles()
for A,B,c,W in D:
    A=(tuple(map(tuple,A[0])),tuple(A[1]),A[2])
    B=(tuple(map(tuple,B[0])),tuple(B[1]),B[2])
    ck(A in P and B in P and c in (0,1) and (A,B,c) not in seen,'profile')
    seen.add((A,B,c))
    E,x,must,N=make_graph(A,B,c);m=len(E)-2;e=F(0);prob=F(0);use=[F(0)]*len(E)
    if '--negative' in sys.argv and len(seen)==1:W[0][0]=str(2*F(W[0][0]))
    for w,U,T in W:
        w=F(w);prob+=w
        ck(w>0 and len(set(U+T))==len(U+T) and all(0<=i<len(E) for i in U+T),'weights')
        ck(must<=set(U+T),'mandatory path')
        ck(not set(T)&{m,m+1} and set(U)&{m,m+1},'illegal continuation mode')
        if m in U and m+1 in U:e+=w
        deg=[0]*N
        for i in U+2*T:
            u,v=E[i];deg[u]+=1;deg[v]+=1;use[i]+=w
        ck(all(d%2==0 for d in deg) and span(N,(E[i] for i in U+T if i<m)),
           'Euler parity or opened disconnection')
    ck(prob==1 and e==F(1,3) and use[m:]==[F(2,3)]*2,'seam law')
    ck(all(u<=F(4,3)*w for u,w in zip(use,x)),'cap')
ck(seen==set(product(P,P,range(2))),'missing profile')
print('PASS 968 winding-two cores including all mark collisions with open continuation')
