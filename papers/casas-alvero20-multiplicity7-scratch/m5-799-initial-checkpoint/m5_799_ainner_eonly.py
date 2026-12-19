from m5_native_ring import FastExt,Field
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,15,16]
for a0,b0,c0,d0 in [(1,0,1,0),(1,0,18,0),(1,1,0,1)]:
 can=[(u,(0,1)) for u in ((0,1,4,15,18) if b0==0 else (0,1))]
 if b0:can.append((None,(16,9,9,1)))
 for u,P in can:
  N=len(P)-1;f=Field(1,1,P);z=(0,)*N;a=(1,)+z[1:];ad=f.fadd;mu=f.fmul
  sc=lambda n:(n%19,)+z[1:]
  U=(0,1)+z[2:] if u is None else sc(u)
  if U==sc(d0):continue
  K=sc(5);amp=mu(sc(4),f.finv(ad(sc(3*d0),U,-3)))
  raw=[(amp,2),(mu(sc(b0),amp),2),(mu(sc(c0),amp),2),(mu(sc(d0),amp),2),(a,1),(mu(U,amp),2),(a,1)]
  rr=list(dict.fromkeys(x for x in raw if any(x[0])));W={k:(rr.index(q) if any(q[0]) else None) for k,q in zip(ks,raw)}
  R=FastExt(7,K,P,precision=5);R.hasse_mark=W[7];R.pairs=[]
  def F(V):return R.evaluation(799,W,V,[w for x,w in rr],7)
  V=[R.monomial(x,0) for x,w in rr];off=[10]+[12 if w==1 else 16 for x,w in rr]+[14]
  assert not any(any(R.digit(q,j)) for q,o in zip(F(V),off) for j in range(o+1)),(b0,c0,d0,u)
  for n in range(1,8):
   B=[R.digit(q,o+n) for q,o in zip(F(V),off)];L=[]
   for i in range(len(V)):
    T=V[:];T[i]=R.add(T[i],R.monomial(a,n));L.append([R.fadd(R.digit(q,o+n),y,-1) for q,o,y in zip(F(T),off,B)])
   Piv,C,A=solve(R,list(map(list,zip(*L))),B)
   if len(Piv)!=len(V):print(b0,c0,d0,u,'rank',n,len(Piv),len(V),C is None,flush=True);break
   if C is None:print(b0,c0,d0,u,'reject',n,flush=True);break
   V=[R.add(x,R.monomial(y,n)) for x,y in zip(V,C)]
  else:print(b0,c0,d0,u,'open',flush=True)
