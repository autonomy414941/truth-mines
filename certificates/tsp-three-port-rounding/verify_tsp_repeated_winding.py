from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
import json
import sys


def check(condition, error):
    if not condition:
        raise ValueError(error)


def blocks(k):
    # Enumerate set partitions with blocks of size at most two by
    # constructing all matchings of occurrence labels.
    from itertools import combinations
    P=list(combinations(range(k),2))
    for n in range(k//2+1):
        for M in combinations(P,n):
            T=[i for pair in M for i in pair]
            if len(T)==len(set(T)):
                yield tuple(sorted((*M,*[(i,) for i in range(k) if i not in T])))


def options(k):
    for P in blocks(k):
        r=len(P)
        for order in permutations(range(r)):
            if order[0]!=0:continue
            for bits in range(1<<r):
                yield P,order,bits


def graph(k,profiles):
    G=[]; around=[]; ends=[]; N=0
    for groups,order,mask in profiles:
        r=len(groups)
        check(sorted(v for group in groups for v in group)==list(range(k)) and
              all(1<=len(c)<=2 for c in groups) and sorted(order)==list(range(r)) and
              0<=mask<1<<r,'profile data')
        around.append(tuple(N+2*i+d for i in order for d in
                            (((mask>>i)&1),1-((mask>>i)&1))))
        D={}
        for i,group in enumerate(groups):
            for flip,j in enumerate(group):
                D[j]=(N+2*i+flip,N+2*i+1-flip)
        ends.append(D)
        C=around[-1]
        for i,(u,v) in enumerate(zip(C,C[1:]+C[:1])):
            G.append((u,v,2 if i%2 else 1,
                      Q(1) if i%2 else 1-Q(len(groups[order[i//2]]),k)))
        N+=2*r
    L,R=ends
    for i in range(k):
        G.append((L[i][0],R[i][1],0,Q(1,k)))
        G.append((R[i][0],L[(i+1)%k][1],0,Q(1,k)))
    return G,around


def canonical(G,around):
    # Number each factor starting with either directed endpoint of
    # each physical marked edge, first stepping across that mark.
    def numbering(C,offset):
        for i in range(len(C)):
            d=(-1)**(i%2)
            yield {C[(i+d*j)%len(C)]:offset+j for j in range(len(C))}
    return min(tuple(sorted((min(P[u],P[v]),max(P[u],P[v]),tag,x)
                            for u,v,tag,x in G))
               for A,B in [(around[0],around[1]),(around[1],around[0])]
               for T,U in product(numbering(A,0),numbering(B,len(A)))
               for P in [T|U])


def replay(k,G,C,D):
    N=sum(map(len,C));prob=Q(0);use=[Q(0)]*len(G)
    mandatory={i for i,(_,_,tag,_) in enumerate(G) if tag==2}
    for w,odd,dbl in D:
        w=Q(w);prob+=w
        check(w>0 and len(odd+dbl)==len(set(odd+dbl)) and
              mandatory<=set(odd+dbl),'invalid state')
        deg=[0]*N;adj=[set() for _ in deg]
        for i in odd+2*dbl:
            check(0<=i<len(G),'edge index')
            a,b,_,_=G[i];use[i]+=w;deg[a]+=1;deg[b]+=1
            adj[a].add(b);adj[b].add(a)
        queue=[0]; seen={0}
        for a in queue:
            for b in adj[a]-seen:
                seen.add(b);queue.append(b)
        check(len(seen)==N and all(d%2==0 for d in deg),'Euler law')
    check(prob==1 and all(u<=Q(6,5)*g[3] for u,g in zip(use,G)),'mass or cap')


for k,count in [(3,8),(4,69)]:
    P=Path(__file__).with_name(f'tsp-repeated-winding-{k}.json')
    D=json.loads(P.read_text())
    observed=set()
    for A,B,_,W in D:
        G,C=graph(k,[A,B])
        if '--negative' in sys.argv and k==3 and not observed:
            W[0][0]=str(Q(W[0][0])*2)
        replay(k,G,C,W)
        observed.add(canonical(G,C))
    expected=set()
    for A,B in product(options(k),repeat=2):
        if max(sum(len(v)==2 for v in Z[0]) for Z in (A,B))<k-2:continue
        expected.add(canonical(*graph(k,[A,B])))
    check(observed==expected and count==len(expected)==len(D),'complete orbit check')
    print('PASS repeated winding',k,'all exact orbits',count)
