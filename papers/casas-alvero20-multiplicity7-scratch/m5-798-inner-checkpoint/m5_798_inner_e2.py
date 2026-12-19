from itertools import product,combinations
from m5_native_ring import FastExt,Field
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[8,9,10,11,15,16]
for A in [True,False]:
 G=(0,1) if A else (1,0,1);N=len(G)-1
 f=Field(1,1,G);a=(1,)+(0,)*(N-1);z=(0,)*N;ad=f.fadd;mu=f.fmul
 def sc(n,x=a):return ad(z,x,n)
 us=[sc(k) for k in (0,-2,-3,-4)] if A else [a,sc(-1),(0,1),(0,18)]
 for u,(i,j,k) in product(us,product(range(2),repeat=3)):
  if k and A:continue
  if A:
   # e fixes the first root in the double residue, r the second.
   roots=[(a,i),(z,0),(a,j),(a,0),(u,0),(a,1)]
  else:
   # k selects whether e or r is the one noncentral root of residue zero.
   roots=[(a,0),(z,i),(z,j),(z,k),(u,0),(z,1-k)]
  r2=ad(u,a,-1) if A else u
  K=sc(-9,f.finv(sc(5,mu(r2,r2))))
  V0=list(dict.fromkeys(t for t in roots if t!=(z,0)))
  W={l:(V0.index(t) if t!=(z,0) else None) for l,t in zip(ks,roots)}
  R=FastExt(2,K,G,precision=7);R.hasse_mark=None
  R.pairs=[(i,j) for i,j in combinations(range(len(V0)),2) if V0[i][0]==V0[j][0]]
  anchor=next(i for i,(x,j) in enumerate(V0) if x==a)
  off=[3,4]+[7]*(len(V0)-1)+[6]*len(R.pairs)
  def F(V):
   H,*Q=R.evaluation(798,W,V,[1]*len(V0),7);Y=Q[anchor]
   return [H,R.add(Y,H,-2)]+[R.add(x,Y,-1) for j,x in enumerate(Q[:len(V0)]) if j!=anchor]+Q[len(V0):]
  V=[R.monomial(x,0) for x,k0 in V0]
  if any(any(R.digit(q,l)) for q,o in zip(F(V),off) for l in range(o+1)):
   print(A,u,i,j,k,'leading reject',flush=True);continue
  for n in range(1,6):
   B=[R.digit(q,o+n) for q,o in zip(F(V),off)];L=[]
   for j0 in range(len(V)):
    T=V[:];T[j0]=R.add(T[j0],R.monomial(a,n));L.append([R.fadd(R.digit(q,o+n),w,-1) for q,o,w in zip(F(T),off,B)])
   P,C,D=solve(R,list(map(list,zip(*L))),B)
   if len(P)!=len(V):print(A,u,i,j,k,'rank',n,len(P),len(V),C is None,flush=True);break
   if C is None:print(A,u,i,j,k,'reject',n,flush=True);break
   V=[R.add(x,R.monomial(w,n)) for x,w in zip(V,C)]
  else:print(A,u,i,j,k,'open',flush=True)
