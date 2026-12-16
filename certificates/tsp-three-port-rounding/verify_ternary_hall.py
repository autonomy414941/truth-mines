"""Exact contracted law for which every matching of the two exterior group triples fails."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import json

r=json.loads(Path(__file__).with_name('ternary-hall-obstruction.json').read_text())
U=[(3,4),(5,6),(7,8),(9,10)]
n=11
Y={(a,b):F(w) for a,b,w in r['support']}
E=list(Y);G=E+U
if len(Y)!=13 or any(not 0<w<1 for w in Y.values()) or set(Y)&set(U):
    raise ValueError('support')
if any(sum(x for e,x in Y.items() if v in e)!=1 for v in range(n)):
    raise ValueError('degree')
for mask in range(1,16):
    A={a for i,e in enumerate(U) if mask>>i&1 for a in e}
    if sum(w for (a,b),w in Y.items() if (a in A)!=(b in A))<2:
        raise ValueError('cut')
u=r['unit'];X,H=r['groups']
if (u,u+1) not in U:raise ValueError('contracted pair')
for v,T in [(u,X),(u+1,H)]:
    I=[i for a in T for i in a]
    if len(T)!=3 or sorted(I)!=[i for i,e in enumerate(E) if v in e]:
        raise ValueError('group partition')
    if any(sum(Y[E[i]] for i in a)!=F(1,3) for a in T):raise ValueError('group mass')
M=Counter();load=Counter();D=[[F(0)]*3 for _ in range(3)]
for z,b,w in r['states']:
    w=F(w)
    q=dict(zip(G,map(int,b),strict=True));R={0}
    if z not in (0,1,2) or w<=0 or min(q[e] for e in U)<1:raise ValueError('state')
    for _ in range(n):
        for e,m in q.items():
            if m and R.intersection(e):R.update(e)
    if len(R)!=n or any(sum(m for e,m in q.items() if v in e)%2!=(v<3 and v!=z) for v in range(n)):
        raise ValueError('connectivity or parity')
    M[z]+=w
    for e,m in q.items():load[e]+=w*m
    for i,A in enumerate(X):
        for j,B in enumerate(H):
            if sum(q[E[a]] for a in A+B)%2:D[i][j]+=w
if M!={i:F(1,3) for i in range(3)} or any(load[e]>F(4,3)*w for e,w in (Y|dict.fromkeys(U,1)).items()):
    raise ValueError('law')
L,Q=r['rectangle']
if len(L)+len(Q)!=4 or any(D[i][j]>=F(2,9) for i in L for j in Q):
    raise ValueError('Hall rectangle')
if any(all(D[i][j]>=F(2,9) for i,j in enumerate(p)) for p in permutations(range(3))):
    raise ValueError('unexpected feasible matching')
print('PASS actual compressed robust law excludes every ternary attachment matching')
