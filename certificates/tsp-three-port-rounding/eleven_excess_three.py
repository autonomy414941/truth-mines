"""Exact candidate generation for unit-free eleven-slot support excess three."""
from itertools import combinations
from fractions import Fraction as F
from math import gcd,lcm
from pathlib import Path
from fast_small_linear import positive_candidates
import json

N=11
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
    fixed={primitive(q) for mask,q in rows.items() if mask.bit_count()==8 and any(q[:-1])}
    full_zero=any(mask.bit_count()==8 and not any(q) for mask,q in rows.items())
    candidate=positive_candidates(slopes,sorted(equal),None if full_zero else fixed)
    for x,Y in set(candidate):
        score={s:sum(a*b for a,b in zip(q,x+(1,))) for s,q in rows.items()}
        forbid={frozenset(e) for e in G}
        feasible=set(s for s,t in score.items() if t>=0)
        active={s for s,t in score.items() if t==0}
        def rec(vertices,U,old):
            if len(U)==4:
                if old[-1] not in active:return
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

if __name__=='__main__':
 import sys
 T=json.loads(Path('eleven-support-excess-3-canonical.json').read_text())
 if len(T)!=2377:raise ValueError('support types')
 c=int(sys.argv[1]);k=int(sys.argv[2])
 out=Path(f'eleven-excess-three-labels-{c}.jsonl')
 with out.open('w') as f:
    for j,G in enumerate(T):
        if j%k!=c:continue
        G=tuple(map(tuple,G))
        S,e,d=inspect(G)
        for m in sorted(S):f.write(json.dumps([(a,b,str(w)) for a,b,w in m],separators=(',',':'))+'\n')
        f.flush()
        print(j,e,d,len(S),flush=True)
