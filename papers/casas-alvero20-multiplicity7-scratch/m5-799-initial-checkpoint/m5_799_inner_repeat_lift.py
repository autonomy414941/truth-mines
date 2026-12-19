from itertools import product
from pivot_lift_hasse_dd import HasseDDRing
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,15,16]
for d,e,r,u0 in product([0,1],[0,1],[0,1],[(0,0),(1,0),(10,0),(15,0),(14,0),(14,1)]):
 K=14 if e==0 else 17
 raw=[(1,0),(14,0),(0,0),(14,d),(14,e),u0,(14,r)]
 rr=list(dict.fromkeys([(14,0),(14,1)]+[x for x in raw if x[0]]));W={k:(rr.index(q) if q[0] else None) for k,q in zip(ks,raw)}
 R=HasseDDRing(6,K,(0,1),precision=5);R.hasse_mark=W[7];R.pairs=[(0,1)]
 off=[(9 if W[10]==W[15] else 8) if e==r else 7]+[11]*len(rr)+[10,10]
 def F(V):return R.evaluation(799,W,V,[1]*len(rr),7)
 V=[R.monomial((x,),0) for x,i in rr]
 if any(any(R.digit(q,j)) for q,o in zip(F(V),off) for j in range(o+1)):
  print(d,e,r,u0,'leading',flush=True);continue
 for n in range(1,9):
  B=[R.digit(q,o+n) for q,o in zip(F(V),off)];L=[]
  for j in range(len(V)):
   T=V[:];T[j]=R.add(T[j],R.monomial((1,),n));L.append([R.fadd(R.digit(q,o+n),w,-1) for q,o,w in zip(F(T),off,B)])
  Ps,C,A=solve(R,list(map(list,zip(*L))),B)
  if len(Ps)!=len(V):print(d,e,r,u0,'rank',n,len(Ps),len(V),C is None,flush=True);break
  if C is None:print(d,e,r,u0,'reject',n,flush=True);break
  V=[R.add(x,R.monomial(y,n)) for x,y in zip(V,C)]
 else:print(d,e,r,u0,'open',flush=True)
