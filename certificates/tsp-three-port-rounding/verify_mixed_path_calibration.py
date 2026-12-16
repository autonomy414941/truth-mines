"""Integer replay of the two-rail calibration and its explicit mixed law."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from sys import argv

def rail(i,j,L):
    return i*(L+1)+j

def model(L):
    s,t=2*L+2,2*L+3
    P=[[tuple(sorted((rail(i,j,L),rail(i,j+1,L)))) for j in range(L)] for i in range(2)]
    Q=[]
    for cut,terminal in [(0,s),(L,t)]:
        a,b=rail(0,cut,L),rail(1,cut,L)
        Q.append([(a,b),(a,terminal),(b,terminal)])
    return s,t,P,Q

def check(L,broken=False):
    s,t,P,Q=model(L)
    W={e:2 for z in P for e in z}|{e:1 for z in Q for e in z}
    for S in range(1,1<<t):
        c=sum(w for (a,b),w in W.items() if ((S>>a)^(S>>b))&1)
        if c<4-2*((S>>s)&1):
            raise ValueError('auxiliary path cut')
    load=Counter()
    for mode,oddrail,removed in [(0,0,0)]+[(1,i,e) for i in range(2) for e in range(L)]:
        q=F(1,3) if not mode else F(1,3*L)
        if mode:
            other=1-oddrail
            G=P[oddrail]+[e for j,e in enumerate(P[other]) if j!=removed]*2
            for T in Q:
                G.extend([T[0],T[1+(oddrail if broken else other)]])
        else:
            G=P[0]+P[1]+[e for T in Q for e in T[1:]]
        D=Counter(a for e in G for a in e)
        if {a for a,d in D.items() if d%2}!=({s,t} if mode else set()):
            raise ValueError('wrong calibration parity')
        V={0}
        for _ in W:
            for e in G:
                if V.intersection(e):
                    V.update(e)
        if len(V)!=t+1:
            raise ValueError('disconnected calibration state')
        for e in G:
            load[e]+=q
    for z in Q:
        if any(load[e]!=F(2,3) for e in z):
            raise ValueError('cap load')
    for z in P:
        if any(load[e]!=F(4,3)-F(2,3*L) for e in z):
            raise ValueError('rail load')

if argv[1:]==['--test-bad-cap']:
    check(3,True)
    raise SystemExit(0)
if argv[1:]:
    raise SystemExit('unknown argument')
for L in range(2,7):
    check(L)
    for a,b in product(product(range(3),repeat=L),repeat=2):
        if len({i%2 for i in a})!=1 or len({i%2 for i in b})!=1:
            continue
        if a.count(0)>1 or b.count(0)>1:
            continue
        odd=(a[0]+b[0])%2
        if sum(a+b)<(3*L-2 if odd else 2*L):
            raise ValueError('calibration lower bound')
print('PASS auxiliary path cuts, parity cost extremes, and exact mixed laws')
