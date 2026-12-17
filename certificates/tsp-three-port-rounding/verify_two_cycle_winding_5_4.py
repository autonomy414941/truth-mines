from itertools import product,permutations
from fractions import Fraction as F
from pathlib import Path
import json,sys
def ck(q,msg):
 if not q:raise ValueError(msg)
# Independently discover the alternating mark/seam cycle from its edges.
# Number pairs of cycle edges without relying on the generator rotations.
def canonical(E):
 k=4
 mark={v:v^1 for v in range(16)}
 seam={}
 for j in range(4):
  for u,v in ((2*j,9+2*j),(8+2*j,1+2*((j+1)%4))):
   seam[u]=v;seam[v]=u
 orbit=[]
 for start in range(16):
  t={}; v=start
  for i in range(16):
   t[v]=i
   v=(mark if i%2==0 else seam)[v]
  ck(len(t)==16 and v==start,'bad normalized cycle')
  orbit.append(tuple(sorted(tuple(sorted((t[u],t[v]))) for u,v in E)))
 return min(orbit)

D=json.loads(Path(__file__).with_name('two-cycle-winding-5-4.json').read_text())
seen=set(); seen4=set()
for k,P,O,a,b,W in D:
 ck(k in (2,3,4) and sorted(P)==sorted(O)==list(range(k)) and 0<=a<2**k and 0<=b<2**k,'order/masks')
 key=(k,tuple(P),tuple(O),a,b)
 ck(key not in seen,'duplicate orientation');seen.add(key)
 G=[];paths=set()
 for offset,order,bits in ((0,P,a),(2*k,O,b)):
  C=[]
  for j in order:
   L,R=offset+2*j,offset+2*j+1
   C.extend((R,L) if bits>>j&1 else (L,R))
  for i in range(2*k):
   if i%2:paths.add(len(G))
   G.append((C[i],C[(i+1)%(2*k)]))
 G.extend((2*j,2*k+2*j+1) for j in range(k))
 G.extend((2*k+2*j,2*((j+1)%k)+1) for j in range(k))
 if k==4: seen4.add(canonical(tuple(G[i] for i in paths)))
 if '--negative' in sys.argv and len(seen)==1: W[0][0]=str(2*F(W[0][0]))
 use=[F(0)]*(6*k);tot=F(0)
 for z,U,T in W:
  z=F(z);tot+=z
  ck(z>0 and set(U).isdisjoint(T) and len(U)==len(set(U)) and len(T)==len(set(T)),'invalid weights')
  ck(paths<=set(U)|set(T),'path omitted')
  deg=[0]*(4*k);adj=[[] for _ in deg]
  for i in U+T+T:
   u,v=G[i];deg[u]+=1;deg[v]+=1;adj[u].append(v);adj[v].append(u);use[i]+=z
  Q=[0];seen_v={0}
  for v in Q:
   for u in adj[v]:
    if u not in seen_v:seen_v.add(u);Q.append(u)
  ck(len(Q)==4*k and all(d%2==0 for d in deg),'not Eulerian')
 ck(tot==1,'total law weight')
 for j,z in enumerate(use):
  x=1 if j in paths else F(k-1,k) if j<4*k else F(1,k)
  ck(z<=F(5,4)*x,'coordinate cap')

expected={(k,tuple(range(k)),(0,*O),a,b) for k in (2,3) for O in permutations(range(1,k))
          for a,b in product(range(1<<k),repeat=2)}
ck({z for z in seen if z[0]<4}==expected,'incomplete small enumeration')
# Full cyclic orders, both directions, unlike generator canonical restriction.
def joins(offset,order,mask):
 C=[offset+2*j+(1^((mask>>j)&1)) for j in order]
 return [(u,C[(i+1)%4]^1) for i,u in enumerate(C)]
full=set()
for P,O in product(permutations(range(1,4)),repeat=2):
 for a,b in product(range(16),repeat=2):
  full.add(canonical(joins(0,(0,*P),a)+joins(8,(0,*O),b)))
ck(len(full)==190 and seen4==full and len(seen)==334,'incomplete winding-four coverage')
print('PASS 334 forced-path Eulerian laws, cap 5/4')
