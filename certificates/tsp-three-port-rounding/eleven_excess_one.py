"""Exact candidate generation for unit-free eleven-slot support excess one."""
from itertools import combinations,combinations_with_replacement,product,permutations
from collections import Counter
from fractions import Fraction as F
from math import gcd,lcm
from pathlib import Path
import json

N=11
E=lambda a,b:(min(a,b),max(a,b))
def parts(n,lo=3):
    if not n:yield ()
    else:
        for t in range(lo,n+1):
            for z in parts(n-t,t):yield (t,)+z

def shape(kind,lengths,pure):
    b=1 if kind=='bow' else 2
    G=[];v=b
    def path(a,b,k):
        nonlocal v
        P=[a,*range(v,v+k-1),b];v+=k-1
        G.extend(E(x,y) for x,y in zip(P,P[1:]))
    if kind=='bow':
        for k in lengths:path(0,0,k)
    if kind=='theta':
        for k in lengths:path(0,1,k)
    if kind=='dumb':
        path(0,0,lengths[0]);path(1,1,lengths[1]);path(0,1,lengths[2])
    for k in pure:
        a=v;v+=1;path(a,a,k)
    if v!=N or len(G)!=N+1 or len(set(G))!=len(G):raise ValueError('shape generation')
    return tuple(sorted(G))

def shapes():
    for l in combinations_with_replacement(range(3,12,2),2):
        for p in parts(N+1-sum(l)):yield 'bow',l,p
    for l in combinations_with_replacement(range(1,12),3):
        if l.count(1)>1 or sum(k%2==0 for k in l)>1:continue
        for p in parts(N+1-sum(l)):yield 'theta',l,p
    for J in combinations_with_replacement(range(3,12,2),2):
        for k in range(1,12):
            l=J+(k,)
            for p in parts(N+1-sum(l)):yield 'dumb',l,p

def rref(A,m):
    A=[[F(w) for w in r] for r in A];j0=0;P=[]
    for j in range(m):
        p=next((i for i in range(j0,len(A)) if A[i][j]),None)
        if p is None:continue
        A[p],A[j0]=A[j0],A[p]
        d=A[j0][j];A[j0]=[w/d for w in A[j0]]
        for i in range(len(A)):
            if i!=j0 and A[i][j]:
                d=A[i][j];A[i]=[a-d*b for a,b in zip(A[i],A[j0])]
        P.append(j);j0+=1
    if any(A[i][-1] for i in range(j0,len(A))):return None
    return A[:j0],P

def primitive(row):
    d=lcm(*(w.denominator for w in row))
    a=[int(x*d) for x in row];g=gcd(*a)
    if not g:return tuple(a)
    if next(x for x in a if x)<0:g=-g
    return tuple(v//g for v in a)

def active_rank(rows,d):
    q=rref([tuple(x[:-1])+(0,) for x in rows],d)
    return len(q[1])

def inspect(G):
    out=set()
    A,P=rref([[int(i in e) for e in G]+[1] for i in range(N)],len(G))
    J=[j for j in range(len(G)) if j not in P];d=len(J)
    if d>3:raise ValueError('support dimensions')
    slopes=[[F(0)]*d+[F(0)] for e in G]
    for i,j in enumerate(J):slopes[j][i]=F(1)
    for s,j in enumerate(P):
        slopes[j]=[-A[s][a] for a in J]+[A[s][-1]]
    rows={}
    for k in (4,6,8):
        for S in combinations(range(N),k):
            Z=set(S);cross_idx=[i for i,(a,b) in enumerate(G) if (a in Z)!=(b in Z)]
            row=tuple(sum((slopes[i][j] for i in cross_idx),start=0) for j in range(d))+(sum(slopes[i][-1] for i in cross_idx)-2,)
            rows[sum(1<<a for a in S)]=row
    equal={primitive(q) for q in rows.values() if any(q[:-1])}
    candidate=[]
    for ss in combinations(sorted(equal),d):
        sol=rref([r[:-1]+(-r[-1],) for r in ss],d)
        if sol is None or len(sol[1])!=d:continue
        x=tuple(r[-1] for r in sol[0]);Y=tuple(sum(a*b for a,b in zip(q,x+(1,))) for q in slopes)
        if all(0<w<1 for w in Y):candidate.append((x,Y))
    for x,Y in set(candidate):
        score={s:sum(a*b for a,b in zip(q,x+(1,))) for s,q in rows.items()}
        forbid={frozenset(e) for e in G}
        feasible=set(s for s,t in score.items() if t>=0)
        active={s for s,t in score.items() if t==0}
        def rec(vertices,U,old):
            if len(U)==4:
                A={primitive(rows[s]) for s in old if s in active}
                if active_rank(A,d)<d:return
                p=[0]*N
                for j,i in enumerate(sorted(set(range(N))-set().union(*(set(g) for g in U)))):p[i]=j
                for j,(a,b) in enumerate(U):p[a]=3+2*j;p[b]=4+2*j
                K=tuple(sorted((min(p[a],p[b]),max(p[a],p[b]),w) for (a,b),w in zip(G,Y)))
                out.add(K)
                return
            if len(vertices)<2*(4-len(U)):return
            i,*R=vertices
            if len(vertices)>2*(4-len(U)):rec(R,U,old)
            for j in R:
                if frozenset((i,j)) in forbid:continue
                mask=(1<<i)|(1<<j);new=[s|mask for s in old]
                if any(s.bit_count()>=4 and s not in feasible for s in new):continue
                rec([a for a in R if a!=j],U+[(i,j)],old+new)
        rec(list(range(N)),[],[0])
    return out,len(equal),len(set(candidate))

all_=set()
family=list(shapes())
if len(family)!=29:raise ValueError("kernel subdivisions")
for kind,L,p in family:
    g=shape(kind,L,p)
    S,e,c=inspect(g);all_.update(S)
    print(kind,L,p,'rows',e,'positive candidates',c,'labels',len(S),'total',len(all_),flush=True)
hist=Counter(lcm(*(w.denominator for _,_,w in S)) for S in all_)
if len(all_)!=8020 or hist!={4:6678,6:1262,8:80}:raise ValueError('presentation counts')
print('labeled presentations',len(all_),'denominators',hist)
json.dump([[(a,b,str(w)) for a,b,w in S] for S in sorted(all_)],open('eleven-excess-one-labels.json','w'))
