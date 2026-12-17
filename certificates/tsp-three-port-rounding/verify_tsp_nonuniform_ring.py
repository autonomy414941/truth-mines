from fractions import Fraction as F
from collections import defaultdict
from itertools import product
def edge(a,b): return tuple(sorted((a,b)))
def check(v,msg):
 if not v:raise ValueError(msg)
q,p=4,4
V=list(product(range(q),range(2),range(p)))
h={}; x={}; colors={}
w=[F(0),F(1,p)]+[F(1,2*p)]*(p-2)
def rel(i,b,j):
 if i%2==0:return (i,b,j)
 return (i,b,(-j-b)%p)
def v(i,b,j):return (i,b,j%p)
C=[]
for i in range(q):
 C.append([v(i,b,j) for j in range(p) for b in range(2)])
 for j in range(p):
  for r,res in [(0,w[j]),(1,F(1,2*p))]:
   a,b=rel(i,0,(j+r)%p),rel(i,1,j); e=edge(a,b)
   h[e]=res;x[e]=1-res; colors[e]=1+(r^(i%2))
  e=edge(rel(i,0,j),rel((i+1)%q,1,j))
  x[e]=w[j]+F(1,2*p);colors[e]=0
N=2*p*q
for v0 in V:check(sum(z for e,z in x.items() if v0 in e)==2,'degree')
Z=[e for e,z in x.items() if z==1]
check({colors[e] for e in Z}=={1,2},'must saturate both colors')
check(len({z for e,z in x.items() if colors[e]==0})==3,'nonuniform seam')
Y=defaultdict(F);total=F(0);nwalk=0
for s,j0 in product(range(q),range(p)):
 e0=edge(rel(s,0,j0),rel((s+1)%q,1,j0))
 W0=x[e0]/q
 def rec(k,r,W,J):
  global total,nwalk
  if k==q:
   Q=C[s];i,j=Q.index(rel(s,0,j0)),Q.index(r)
   d=(j-i)%(2*p)
   if d>p:i,d=j,2*p-d
   short=[edge(Q[(i+t)%(2*p)],Q[(i+t+1)%(2*p)]) for t in range(d)]
   for omit in short:
    K=J.copy()
    for j in range(2*p):
     e=edge(Q[j],Q[(j+1)%(2*p)])
     K[e]=0 if e==omit else 2 if e in short else 1
    w=W/len(short)
    # Verify every resulting object, not only its average.
    S={V[0]};U=[V[0]]
    for v0 in V:
     check(sum(m for e,m in K.items() if v0 in e)%2==0,'tour parity')
    for v0 in U:
     for e,m in K.items():
      if m and v0 in e:
       a=next(u for u in e if u!=v0)
       if a not in S:S.add(a);U.append(a)
    check(len(S)==N,'tour disconnected')
    for e,m in K.items():Y[e]+=w*m
    total+=w;nwalk+=1
   return
  i=r[0];Q=C[i];j=Q.index(r)
  incoming=next(e for e in x if colors[e]==0 and r in e)
  for l in (-1,1):
   out=Q[(j+l)%(2*p)];f=edge(r,out)
   if not h[f]:continue
   e=next(e for e in x if colors[e]==0 and out in e)
   nxt=next(u for u in e if u!=out)
   K=J.copy();K[e]=1
   for t in range(2*p):
    g=edge(Q[t],Q[(t+1)%(2*p)])
    K[g]=int(g!=f)
   rec(k+1,nxt,W*h[f]/x[incoming],K)
 rec(1,rel((s+1)%q,1,j0),W0,{e0:1})
check(total==1,'law mass')
for e,t in x.items():
 check(Y[e]<=F(4,3)*t and (colors[e]!=0 or Y[e]==t),'coordinate budget')
print('PASS nonuniform ring optimal-support witness and exact tour law',nwalk)
