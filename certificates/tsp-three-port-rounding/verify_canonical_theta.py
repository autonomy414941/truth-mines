"""Replay canonical mixed laws for all shortened theta-core templates."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path
from sys import argv
import json
import lzma

D = Path(__file__).parent

def certify(n, E, X, q, R, law):
    load = Counter()
    terms = Counter()
    mass = [F(0), F(0)]
    for mode, word, w in law:
        w = F(w)
        r = list(map(int,word))
        if mode not in (0,1) or not w>0 or len(r)!=len(E) or any(t not in (0,1,2) for t in r):
            raise ValueError('malformed state')
        if any(r[j]==0 for j in R):
            raise ValueError('required subdivision edge missing')
        mass[mode]+=w
        J=set()
        deg=[0]*n
        for j,((a,b),c) in enumerate(zip(E,r,strict=True)):
            if c:
                J.add((a,b))
                deg[a]+=c
                deg[b]+=c
                load[j]+=w*c
                if a<2:
                    terms[mode,j]+=w*c
        if any((deg[v]%2)!=(mode if v<2 else 0) for v in range(n)):
            raise ValueError('state parity')
        if any(deg[v]!=2-mode for v in (0,1)) or any(a<2 and c==1 and mode==0 for (a,b),c in zip(E,r,strict=True)):
            raise ValueError('noncanonical terminal use')
        reached={0}
        for _ in range(n):
            for e in J:
                if reached.intersection(e):reached.update(e)
        if len(reached)!=n:
            raise ValueError('state disconnected')
    if mass!=[F(1,3),F(2,3)]:
        raise ValueError('incorrect mode probability')
    for j,((a,b),x) in enumerate(zip(E,X,strict=True)):
        cap=F(4*x,3*q)
        if load[j]>cap:
            raise ValueError('edge budget')
        if a<2 and (terms[0,j]!=cap/2 or terms[1,j]!=cap/2):
            raise ValueError('terminal margin')

def shape(K):
    n=4
    arms=[]
    for L in K:
        V=[2,*range(n,n+L-1),3]
        n+=L-1
        arms.append([tuple(sorted(e)) for e in zip(V,V[1:])])
    return n,arms

def non_direct():
    seen=set()
    for K in product((2,3),repeat=3):
        n,arms=shape(K)
        for A,B in product(permutations(range(3),2),repeat=2):
            Y=Counter()
            for s,(i,j) in enumerate((A,B)):
                cut=(arms[i][0],arms[j][-1])
                for e in sum(arms,[]):
                    if e not in cut:Y[e]+=1
                for v in (cut[0][1],cut[1][1]):
                    Y[s,v]+=1
            E=tuple(sorted(Y))
            X=tuple(Y[e] for e in E)
            R=tuple(i for i,e in enumerate(E) if any(e in arm[1:-1] for arm in arms))
            if (E,X,R) not in seen:
                seen.add((E,X,R))
                yield K,A,B,n,E,X,R

def extreme_model():
    rows=[]
    for i in range(7):
        rows.append((tuple(int(j==i) for j in range(7)),0,True))
    for q in ([0],[1,2,3],[4,5,6],[0,1,4],[0,2,5]):
        rows.append((tuple(int(i in q) for i in range(7)),1,len(rows)>=10))
    out=set()
    for chosen in combinations(rows,6):
        M=[list(map(F,(*r,y))) for r,y,_ in [((1,)*7,2,True),*chosen]]
        j=0
        for i in range(7):
            p=next((p for p in range(j,7) if M[p][i]),None)
            if p is None:break
            M[p],M[j]=M[j],M[p]
            d=M[j][i]; M[j]=[x/d for x in M[j]]
            for u in range(7):
                if u!=j:
                    c=M[u][i]
                    M[u]=[a-c*b for a,b in zip(M[u],M[j])]
            j+=1
        if j!=7:continue
        x=tuple(row[-1] for row in M)
        if all((sum(a*b for a,b in zip(r,x))>=y) if sense else
               (sum(a*b for a,b in zip(r,x))<=y) for r,y,sense in rows):out.add(x)
    return out

def basic_direct(K):
    n,arms=shape(K)
    A,B=arms
    H=A+B+[(2,3)]
    decks=[]
    for i,j in ((A,B),(B,A)):
        decks.append({i[0]:F(1),j[-1]:F(1)})
    for e in A+B:
        decks.append({(2,3):F(1),e:F(1)})
    for i,j in ((A,B),(B,A)):
        for e in i[1:-1]:
            decks.append({(2,3):F(1,2),e:F(1,2),j[0]:F(1,2),j[-1]:F(1,2)})
    result=[]
    for d in decks:
        Y={e:1-d.get(e,0) for e in H}
        degree=Counter()
        for (a,b),x in Y.items():
            degree[a]+=x
            degree[b]+=x
        g={v:2-degree[v] for v in range(2,n) if degree[v]!=2}
        for flags in product((0,1),repeat=len(g)):
            x=Y|{(s,v):w for s,(v,w) in zip(flags,g.items())}
            r=sum(w for s,w in zip(flags,g.values()) if s==0)
            result.append((r,x))
    return n,arms,result

def direct():
    seen=set()
    for K in product(range(2,8),repeat=2):
        if K[0]>K[1]:continue
        n,arms,base=basic_direct(K)
        for j,k in product(range(len(base)),repeat=2):
            a,A=base[j];b,B=base[k]
            if a==1 and j==k:
                W=A
            elif a<1<b:
                p=(1-a)/(b-a)
                W={e:(1-p)*A.get(e,0)+p*B.get(e,0) for e in A.keys()|B.keys()}
            else:continue
            if any(W[e]==W[f]==1 for arm in arms for e,f in zip(arm[1:-2],arm[2:-1])):continue
            Y=tuple(sorted((e,F(w)) for e,w in W.items() if w))
            R=tuple(j for j,(e,w) in enumerate(Y) if w==1 and any(e in arm[1:-1] for arm in arms))
            if (Y,R) in seen:continue
            seen.add((Y,R))
            q=lcm(*(w.denominator for e,w in Y))
            yield n,tuple(e for e,w in Y),tuple(int(w*q) for e,w in Y),q,R

if argv[1:] not in ([],['--test-missing']):
    raise SystemExit('unknown argument')
A=json.loads(lzma.decompress((D/'canonical-theta-laws.xz').read_bytes()))
N=list(non_direct())
if len(A)!=len(N) or len(N)!=282:
    raise ValueError('non-direct coverage')
for (K,A0,B,n,E,X,R),v in zip(N,A,strict=True):
    meta=[list(K),list(A0),list(B),n,[list(e) for e in E],list(X),list(R)]
    if v[:-1]!=meta:
        raise ValueError('non-direct table key')
    certify(n,E,X,2,R,v[-1])
# The exact vertex check here uses the same seven-variable aggregation as
# the proof, but no optimization package and no certificate-generation code.
n,arms,_=basic_direct((3,3))
def aggregate(d):
    A,B=arms
    return (d.get((2,3),0),d.get(A[0],0),d.get(A[-1],0),sum(d.get(e,0) for e in A[1:-1]),
         d.get(B[0],0),d.get(B[-1],0),sum(d.get(e,0) for e in B[1:-1]))
G={aggregate({A[0]:1,B[-1]:1}) for A,B in (arms,arms[::-1])}
G|={aggregate({(2,3):1,e:1}) for e in sum(arms,[])}
G|={aggregate({(2,3):F(1,2),A[1]:F(1,2),B[0]:F(1,2),B[-1]:F(1,2)}) for A,B in (arms,arms[::-1])}
if len(G)!=10 or G!=extreme_model():
    raise ValueError('direct theta aggregate vertices')
B=json.loads(lzma.decompress((D/'canonical-theta-direct-laws.xz').read_bytes()))
if argv[1:]:
    B.pop()
J=list(direct())
if len(J)!=2290 or len(B)!=len(J):
    raise ValueError('direct coverage')
for (n,E,X,q,R),law in zip(J,B,strict=True):
    certify(n,E,X,q,R,law)
print('PASS 282 non-direct and 2290 direct theta canonical laws with mandatory subdivisions')
