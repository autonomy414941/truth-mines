from itertools import product
from collections import Counter
from weighted_pivot import initial_forms
P={};Roots={}
for row in open('mult7-m4-singleouter-pairs.out'):
 if row.startswith('ROOT '):
  i,*v=map(int,row.split()[1:]);Roots[mode][i]=v;continue
 if row.startswith('TABLE '):
  mode,d,bi,ci=map(int,row.split()[1:]); T={};P[mode]=(d,T,bi,ci);Roots[mode]={};continue
 v=row.split()
 if v and len(v)==d+2 and all(x.isdigit() for x in v):
  i,j,*u=map(int,v);T[i,j]=T[j,i]=u
for mode,(d,T,bi,ci) in P.items():
 assert len(T)==169
 for m,g in [(367,17),(1455,10),(2255,6),(3183,7)]:
  ks=[k for k in range(7,19) if m>>(k-7)&1];n=len(ks)
  H,_=initial_forms(m,{k:i for i,k in enumerate(ks)},[1]*(n+1),8,10,7)
  Q=[]
  for (F,S,E),v in H.items():
   if F!=10:continue
   assert S==1 and sum(E)==2 and not E[-1]
   i,j=[i for i,u in enumerate(E) for _ in range(u)]
   Q.append((i,j,v))
  fixed={0:1,1:0,2:0,3:0};fixed[bi]=ci
  w=[H.get((9,1,tuple(int(i==j) for i in range(n+1))),0) for j in range(n)]
  I=sorted(({i for i,x in enumerate(w) if x}|{x for i,j,v in Q for x in (i,j)})-fixed.keys())
  # Modulo the relative Frobenius, orient the first non-base root to orbit index 4.
  out=[];exotic=[]
  for v in product(range(13),repeat=len(I)):

   U=fixed|dict(zip(I,v))
   C=[0]*13
   for i,x in enumerate(w):
    if x:C[U[i]]+=x
   if any(sum(c*Roots[mode][j][k] for j,c in enumerate(C) if c)%19 for k in range(d)):continue
   if any(a%19 for a in C[1:]):
    exotic.append(v);continue
   if any(sum(h*T[U[i],U[j]][k] for i,j,h in Q)%19 for k in range(d)):continue
   out.append(v)
  print(mode,m,[ks[i] for i in I],len(out),n-4-len(I),len(exotic),flush=True)
  for v in exotic:
   print("exotic",mode,m,n,*[fixed.get(i,v[I.index(i)] if i in I else -1) for i in range(n)],flush=True)
  for v in out:
   print('layout',mode,m,n,*[fixed.get(i,v[I.index(i)] if i in I else -1) for i in range(n)],flush=True)
