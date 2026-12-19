from itertools import product
s=open('m4_grouped_exact.py').read();exec(s[:s.index('for line')])
R=HasseDDRing(1,1,(1,0,1));a=(1,0);z=(0,0);ks=[8,9,10,11,15,16]
def pw(x,j):
 t=a
 for _ in range(j):t=R.fmul(t,x)
 return t
def sc(k,x=a):return R.fadd(z,x,k)
ad=R.fadd;mu=R.fmul
PP=list(product(range(19),repeat=2))
Bs=[x for x in PP if pw(x,2) in ((4,0),(2,0))]
Cs=[x for x in PP if pw(x,2) in (z,(3,0))]
for b,c in product(Bs,Cs):
 d=a;e=z;u=sc(-1);r=z
 q3=sc(8);q2=ad(sc(-5,pw(c,3)),c,-4)
 q1=ad(ad(sc(3,pw(b,4)),pw(b,2)),mu(b,q2),10)
 assert q1==sc(-5)
 def F0(x):return ad(ad(ad(sc(-3,pw(x,5)),pw(x,3),8),mu(q2,pw(x,2))),mu(q1,x))
 K=mu(ad(F0(a),F0(b),-1),R.finv(ad(pw(b,12),a,-1)))
 Q0=ad(ad(z,K,-1),q2,-1)
 def Q(x):return ad(ad(mu(K,pw(x,12)),F0(x)),Q0)
 if any(c) and any(Q(c)):continue
 print('leading',b,c,K,Q0,flush=True)
 if not any(K) or not any(Q0):print('nonadjacent zero',b,c,flush=True);continue
 assert not any(Q(b)) and not any(Q(d)) and not any(Q(u))
 vl=[b,c,d,e,u,r]
 ring=ExtRing(7,K,(1,0,1),precision=4)
 ix=list(dict.fromkeys(q for q in vl if any(q))); W={k:(ix.index(q) if any(q) else None) for k,q in zip(ks,vl)}
 ring.hasse_mark=None;ring.pairs=[]
 def F(V):
  H,*EE=ring.evaluation(798,W,V,[1]*len(ix),7)
  E=EE[ix.index(a)]
  return [H,ring.add(E,H,-14)]+[ring.add(F,E,-1) for j,F in enumerate(EE) if j!=ix.index(a)]
 V=[ring.monomial(q,0) for q in ix];off=[9,10]+[12]*(len(ix)-1)
 if any(any(ring.digit(q,j)) for q,o in zip(F(V),off) for j in range(o+1)):
  print('leading reject',b,c);continue
 for n in range(1,8):
  B=[ring.digit(q,o+n) for q,o in zip(F(V),off)];L=[]
  for j in range(len(V)):
   T=V[:];T[j]=ring.add(T[j],ring.monomial(a,n));L.append([ring.fadd(ring.digit(q,o+n),w,-1) for q,o,w in zip(F(T),off,B)])
  P,C,A=solve(ring,list(map(list,zip(*L))),B)
  if len(P)!=len(ix):print('rank',b,c,n,len(P),len(ix),C is None,flush=True);break
  if C is None:print('reject',b,c,n,flush=True);break
  V=[ring.add(q,ring.monomial(w,n)) for q,w in zip(V,C)]
 else:print('open',b,c,flush=True)
