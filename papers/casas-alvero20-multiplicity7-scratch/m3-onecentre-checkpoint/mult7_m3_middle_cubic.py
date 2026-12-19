from math import comb
from weighted_pivot import initial_forms
from pivot_lift_hasse_dd import HasseDDRing
P={};Roots={}
for l in open('mult7-m3-middle-pairs.out'):
 if l.startswith('TABLE '):
  mode,d=map(int,l.split()[1:]);Roots[mode]=[]
 elif l.startswith('MOD '):P[mode]=tuple(map(int,l.split()[1:]))
 elif l.startswith('ROOT '):Roots[mode].append(tuple(map(int,l.split()[2:])))
GS={}
for l in open('mult7-m3-bczero-seed.in').read().splitlines()[1:]:
 m,g,n,*_=map(int,l.split());GS[m]=g
for l in open('mult7-m3-middle-quadratic.out'):
 if not l.startswith('layout '):continue
 mode,M,n,*v=map(int,l.split()[1:]);F=P[mode];d=len(F)-1;R=HasseDDRing(1,1,F);Z=(0,)*d;O=(1,*Z[1:]);A=Roots[mode][2]
 add=R.fadd;mul=R.fmul;inv=R.finv
 def sc(n,x=O):return add(Z,x,n)
 def pw(x,n):
  r=O
  for _ in range(n):r=mul(r,x)
  return r
 g=GS[M];b=A if mode else Z;c=Z if mode else A;z=A
 q1=sc(12*g,mul(b,b));q2=sc(-10*g,c)
 K=add(add(sc(5*g),q1,7),q2,16)
 Q0=add(add(sc(-6*g),q1,-8),q2,-17)
 def der(x):
  return add(add(add(q1,mul(q2,x),2),sc(3*g,pw(x,2))),mul(K,pw(x,11)),12)
 def Q(x):
  return add(add(add(add(Q0,mul(q1,x)),mul(q2,pw(x,2))),sc(g,pw(x,3))),mul(K,pw(x,12)))
 assert all(not any(Q(x)) for x in Roots[mode][1:])
 Ha=add(add(sc(10*g),q2,16),K,-11)
 Hz=sc(168*g,b) if mode else sc(-160*g)
 Ea=sc(-1,der(O))
 Ez=add(der(z),sc(24*g,mul(b,add(b,O,-1)))) if mode else add(der(z),sc(-10*g,add(mul(c,c),O,-1)))
 Det=add(mul(Ha,Ez),mul(Hz,Ea),-1);assert any(Det);I=inv(Det)
 ks=[k for k in range(7,19) if M>>(k-7)&1];assert len(ks)==n
 H,_=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(n+1),9,12,7)
 PP={11:[],12:[]}
 for (W,t,e),q in H.items():
  if W in PP:
   assert t==1 and sum(e)==W-9 and e[-1]==0
   PP[W].append((q,[i for i,n in enumerate(e) for _ in range(n)]))
 i_free=v.index(-1)
 assert all(i_free not in ix for q,ix in PP[11])
 def evaluate(free):
  roots=[(Z,O,A)[j] if j>=0 else free for j in v]
  pos=dict(zip(ks,roots))
  C=[0]*20;U=[Z]*20
  for j in range(18,1,-1):
   if j>=7 and j not in pos:continue
   x=pos.get(j,Z);c0=-comb(20,j)//19
   C[j]=(c0-sum(comb(k,j)*C[k] for k in range(j+1,19)))%19
   y=sc((20-j)*c0,x)
   for k in range(j+1,19):
    y=add(y,add(U[k],x,(k-j)*C[k]),-comb(k,j))
   U[j]=y
  v0=Z;g4=comb(20,11)//19
  for k in range(10,19):v0=add(v0,U[k],comb(k,10))
  for k in range(11,19):g4+=comb(k,11)*C[k]
  g4%=19
  q11=add(sc(-165*g4,pw(b,3)),mul(v0,pw(b,2)),-45)
  q21=add(sc(-55*g4,pw(c,2)),mul(v0,c),-10)
  def Y(x):
   return add(add(add(add(mul(K,pw(x,13)),mul(v0,pw(x,3))),sc(g4,pw(x,4))),mul(q11,x)),mul(q21,pw(x,2)))
  huy=add(add(add(sc(6*g4),K,-1),v0,5),add(sc(7,q11),q21,16))
  fy=add(Y(z),Y(O),-1)
  da=mul(I,add(mul(Hz,fy),mul(huy,Ez),-1))
  dz=mul(I,add(mul(Ea,huy),mul(Ha,fy),-1))
  corr=[(Z,da,dz)[j] if j>=0 else Z for j in v]
  h=Z
  for q,(i,j,k) in PP[12]:h=add(h,mul(mul(roots[i],roots[j]),roots[k]),q)
  for q,(i,j) in PP[11]:h=add(h,add(mul(corr[i],roots[j]),mul(corr[j],roots[i])),q)
  return h
 t=[evaluate(x) for x in Roots[mode]]
 print(mode,M,'fails',sum(map(any,t)),'survive',[i for i,r in enumerate(t) if not any(r)],flush=True)
