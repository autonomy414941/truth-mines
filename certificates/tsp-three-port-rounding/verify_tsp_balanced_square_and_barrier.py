from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json


def ck(flag, message):
    if not flag:
        raise ValueError(message)


def graph(q):
    return [(2*j+i, 2*((j+1)%(2*q))+(i^p), j,p)
            for j in range(2*q) for p,i in product(range(2), repeat=2)]


def replay(n, E, X, states, cap, integral=False):
    expected=[F(0)]*len(E)
    total=F(0)
    for w,(once,twice) in states:
        w=F(w)
        ck(w>0 and len(set(once+twice))==len(once)+len(twice),'law entry')
        ck(all(isinstance(i,int) and 0<=i<len(E) for i in once+twice),'edge index')
        deg=[0]*n; adj=[set() for _ in deg]
        for j in once+2*twice:
            u,v=E[j]
            deg[u]+=1;deg[v]+=1
            adj[u].add(v);adj[v].add(u)
            expected[j]+=w
        seen={0}; queue=[0]
        for u in queue:
            for v in adj[u]-seen:
                seen.add(v);queue.append(v)
        ck(len(seen)==n and all(d%2==0 for d in deg),'Euler structure')
        ck(not integral or all(d==2 for d in deg),'Hamilton structure')
        total+=w
    ck(total==1 and all(z<=cap*x for z,x in zip(expected,X)),'marginal cap')


HERE=Path(__file__).parent
P=json.loads((HERE/'tsp-balanced-even-q3.json').read_text())
E=[(u,v) for u,v,j,p in graph(3) if j%2==0 or p==0]
ck(list(map(tuple,P['edges']))==E,'q3 ordering')
X=[F(2,3) if j%2 else F(1) if p else F(1,3)
   for _,_,j,p in graph(3) if j%2==0 or p==0]
replay(12,E,X,P['states'],F(1),True)

Q=json.loads((HERE/'tsp-carve-barrier-two-square.json').read_text())
E0=[(2*j+i,2*((j+1)%4)+(i^p),j,p)
    for j in range(4) for i,p in product(range(2),repeat=2)]
X=[F(v,4) for v in Q['x']]
ck(len(X)==16 and all(0<=x<=1 for x in X),'input')
ck(all(sum(x for x,(u,v,_,_) in zip(X,E0) if i in (u,v))==2
       for i in range(8)),'degrees')
ck(all(sum(x for x,(u,v,_,_) in zip(X,E0) if (S>>u^S>>v)&1)>=2
       for S in range(1,128)),'subtour cuts')
ck(all(sum(x for x,(_,_,j,_) in zip(X,E0) if j==a)==F(5,4)
       for a in (1,3)),'bundle sums')
ck(all(sum(x for x,(u,v,j,_) in zip(X,E0) if j%2 and i in (u,v))<=1
       for i in range(8)),'port cap')
# Infer the full box by testing both endpoint slopes of each affine
# coordinate. At mass 5/4 the b=2 part has probability 1/4.
forced=[]
for a in range(4):
    bounds=[(F(0),F(1))]
    for x,(_,_,j,p) in zip(X,E0):
        if j!=a:continue
        lo=max(F(0),4*x-3) if a%2==0 else F(0)
        hi=min(F(1),4*x)
        bounds.append((lo,hi) if p else (1-hi,1-lo))
    l=max(a for a,_ in bounds); h=min(b for _,b in bounds)
    ck(l==h,'local choice not uniquely feasible')
    forced.append(l)
ck(forced==[1,1,0,0], 'even global pattern')
E=[(u,v) for x,(u,v,_,_) in zip(X,E0) if x]
ck(list(map(tuple,Q['edges']))==E,'barrier ordering')
replay(8,E,[x for x in X if x],Q['states'],F(20,19))
print('PASS balanced critical three-square law and exact unequal carve barrier')
