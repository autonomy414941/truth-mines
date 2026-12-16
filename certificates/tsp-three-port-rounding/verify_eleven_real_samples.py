"""Standard-library replay for distinct sampled non-half-integral eleven-slot extrema."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations,product
from math import lcm
from pathlib import Path
from sys import argv
import json

n=11
P={0,1,2};U=[(i,i+1) for i in range(3,n,2)]
aut=[p+tuple(v for pair,r in zip(Q,flip) for v in pair[::1-2*r])
     for p in permutations(sorted(P)) for Q in permutations(U)
     for flip in product(range(2),repeat=len(U))]
cuts=[]
for s in range(1,1<<(n-1)):
    Z={i for i in range(n) if s>>i&1}; b=1 if 0<s&7<7 else 2
    cuts.append((Z,b))
S=json.loads(Path(__file__).with_name('eleven-real-all-laws.json').read_text())
if '--test-empty' in argv:S[0]['k']=0;S[0]['states']=[]
seen=set();hist=Counter();earless=0
for q in S:
    for a,b,w in q['support']:
        if type(a) is not int or type(b) is not int or not 0<=a<b<n:raise ValueError('invalid edge')
    Y={(a,b):F(w) for a,b,w in q['support']}
    if len(Y)!=len(q['support']) or set(Y).intersection(U):raise ValueError('duplicate or unit overlap')
    if any(not 0<w<1 for w in Y.values()):raise ValueError('unit-free support')
    d=lcm(*(w.denominator for w in Y.values()))
    if d!=q['den'] or d<=2:raise ValueError('denominator')
    key=min(tuple(sorted((min(p[a],p[b]),max(p[a],p[b]),w) for (a,b),w in Y.items())) for p in aut)
    if key in seen:raise ValueError('duplicate orbit')
    seen.add(key);hist[d]+=1
    nbr=[{a^b^i for (a,b),w in Y.items() if i in (a,b) and w==F(1,2)} for i in range(n)]
    if not any(len(nbr[a])==len(nbr[b])==2 and nbr[a]&nbr[b] for a,b in U):earless+=1
    E=Y|{g:F(1) for g in U}
    if any(sum(w for g,w in Y.items() if i in g)!=1 for i in range(n)):raise ValueError('degree')
    # Every tight union-of-pairs row is also a global tight cut in any cubic gluing.
    A=[[F(i in g) for g in Y] for i in range(n)]
    for Z,b in cuts:
        f=lambda g:(g[0] in Z)!=(g[1] in Z)
        h=sum(w for g,w in E.items() if f(g))
        if h<b:raise ValueError('cut')
        if h==b and not Z&P and all((a in Z)==(b in Z) for a,b in U):
            A.append([F(f(g)) for g in Y])
    # Complement orientation can miss the pair union containing slot 10.
    for mask in range(1,1<<len(U)):
        Z={v for j,g in enumerate(U) if mask>>j&1 for v in g}
        f=lambda g:(g[0] in Z)!=(g[1] in Z)
        if sum(w for g,w in Y.items() if f(g))==2:A.append([F(f(g)) for g in Y])
    rank=0
    for j in range(len(Y)):
        i=next((p for p in range(rank,len(A)) if A[p][j]),None)
        if i is None:continue
        A[i],A[rank]=A[rank],A[i]
        for i in range(rank+1,len(A)):
            p=A[i][j]/A[rank][j]
            if p:A[i]=[v-p*w for v,w in zip(A[i],A[rank])]
        rank+=1
    if rank!=len(Y):raise ValueError('not extreme rank')
    k=q['k']
    if type(k) is not int or k<=0 or not q['states']:raise ValueError('empty law')
    mode=[0]*3; L={g:0 for g in E}
    for z,s,w in q['states']:
        if z not in P or type(w) is not int or w<=0:raise ValueError('mode or weight')
        vals=dict(zip(E,map(int,s),strict=True));reach={0};mode[z]+=w
        while True:
            old=len(reach)
            for g,t in vals.items():
                if t and reach.intersection(g):reach.update(g)
            if len(reach)==old:break
        if len(reach)!=n:raise ValueError('connectivity')
        if any(sum(w for g,w in vals.items() if i in g)%2!=(i in P-{z}) for i in range(n)):
            raise ValueError('parity')
        for g,t in vals.items():L[g]+=w*(2-t%2 if g in U else t)
    if mode!=[k]*3 or any(v>4*k*E[g] for g,v in L.items()):
        raise ValueError('mass or budget')
if hist!={4:162,6:66,8:7}:raise ValueError('orbit count',hist)
print(f'PASS {len(S)} non-half-integral eleven-slot extreme orbits; denominators {dict(hist)}; earless {earless}')
