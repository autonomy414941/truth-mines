from math import comb
from itertools import product
from collections import Counter
from functools import lru_cache
from weighted_pivot import initial_forms
from mult7_fast_field import HasseDDRing
data={}
for l in open('mult7-m4-singleouter-pairs.out'):
 if l.startswith('TABLE '):
  mode,d,b,c=map(int,l.split()[1:]);root=[];data[mode]=[b,c,root,None]
 elif l.startswith('MOD '):data[mode][3]=tuple(map(int,l.split()[1:]))
 elif l.startswith('ROOT '):root.append(tuple(map(int,l.split()[2:])))
GS={367:17,1455:10,2255:6,3183:7}
@lru_cache(None)
def setup(mode,M):
 typ,zi,root,F=data[mode];d=len(F)-1;R=HasseDDRing(1,1,F);z=root[0];o=root[1];y=root[zi]
 add=R.fadd
 @lru_cache(8192)
 def mul(a,b):return R.fmul(a,b)
 def sc(n,x=o):return add(z,x,n)
 def pw(x,n):
  r=o
  for j in range(n):r=mul(r,x)
  return r
 g=GS[M];q1=sc(6*g,pw(y,3)) if typ==1 else z;q2=sc(2*g,pw(y,2)) if typ==2 else z;q3=sc(-11*g,y) if typ==3 else z
 K=add(add(add(sc(6*g),q1,7),q2,16),q3,5)
 p1=sc(18*g,pw(y,2)) if typ==1 else z;p2=sc(4*g,y) if typ==2 else z;p3=sc(-11*g) if typ==3 else z
 ks=[k for k in range(7,19) if M>>(k-7)&1];n=len(ks);C=[0]*20;V=[[0]*n for _ in C];g5=comb(20,12)//19
 for i in range(18,1,-1):
  if i>=7 and i not in ks:continue
  a=-comb(20,i)//19
  C[i]=(a-sum(comb(j,i)*C[j] for j in range(i+1,19)))%19
  for k in range(n):V[i][k]=(-sum(comb(j,i)*V[j][k] for j in range(i+1,19)))%19
  if i in ks:V[i][ks.index(i)]=((20-i)*a-sum(comb(j,i)*(j-i)*C[j] for j in range(i+1,19)))%19
 for j in range(12,19):g5+=comb(j,12)*C[j]
 g5%=19
 sigma=[sum(comb(j,11)*V[j][i] for j in range(11,19))%19 for i in range(n)]
 D=[]
 for x in root:D.append(add(add(add(add(q1,mul(q2,x),2),mul(q3,pw(x,2)),3),sc(4*g,pw(x,3))),mul(K,pw(x,11)),12))
 Ha=add(add(add(sc(18*g),q2,16),q3,10),K,-11)
 Hy=add(add(sc(7,p1),p2,16),p3,5)
 def C1(x):return add(add(mul(p1,add(x,o,-1)),mul(p2,add(pw(x,2),o,-1))),mul(p3,add(pw(x,3),o,-1)))
 Ea=sc(-1,D[1]);Ey=add(D[zi],C1(y))
 Det=add(Ha,Hy) if zi==1 else add(mul(Ha,Ey),mul(Hy,Ea),-1)
 I=R.finv(Det)
 def shifts(sig):
  q11=add(sc(-495*g5,pw(y,4)),mul(sig,pw(y,3)),-165) if typ==1 else z
  q21=add(sc(-220*g5,pw(y,3)),mul(sig,pw(y,2)),-55) if typ==2 else z
  q31=add(sc(-66*g5,pw(y,2)),mul(sig,y),-11) if typ==3 else z
  def Y(x):return add(add(add(add(add(mul(K,pw(x,13)),mul(sig,pw(x,4))),sc(g5,pw(x,5))),mul(q11,x)),mul(q21,pw(x,2))),mul(q31,pw(x,3)))
  F0=add(add(add(sc(12*g5),sig,6),K,-1),add(add(sc(7,q11),q21,16),q31,5))
  yr=[Y(x) for x in root];E0=add(yr[zi],yr[1],-1)
  if zi==1:da=dy=sc(-1,mul(I,F0))
  else:
   da=mul(I,add(mul(Hy,E0),mul(F0,Ey),-1))
   dy=mul(I,add(mul(Ea,F0),mul(Ha,E0),-1))
  out=[z]
  for j,x in enumerate(root[1:],1):
   h=add(add(add(yr[1],yr[j],-1),mul(D[1],da)),mul(C1(x),dy),-1)
   v=mul(h,R.finv(D[j]));out.append(v)
   if j==1:assert v==da
   if j==zi:assert v==dy
  return out
 U=shifts(z);V=[add(y,x,-1) for x,y in zip(U,shifts(o))]
 H,_=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(n+1),8,11,7)
 PP={9:[],10:[],11:[]}
 for (w,t,e),v in H.items():
  if w in PP:
   assert t==1 and sum(e)==w-8 and e[-1]==0
   PP[w].append((v,[i for i,n in enumerate(e) for _ in range(n)]))
 return R,root,ks,PP,sigma,U,V,mul
C=Counter()
for row in open('mult7-m4-singleouter-quadratic.out'):
 if not row.startswith(('layout','exotic')):continue
 kind,mode,M,n,*v=row.split();mode,M,n=map(int,(mode,M,n));v=list(map(int,v))
 R,root,ks,H,sig,U,V,mul=setup(mode,M);z=root[0];add=R.fadd
 a0=a1=z
 if kind=='exotic':
  for c,(i,) in H[9]:a0=add(a0,U[v[i]],c);a1=add(a1,V[v[i]],c)
  for c,(i,j) in H[10]:a0=add(a0,mul(root[v[i]],root[v[j]]),c)
  P=[]
 else:
  for c,(i,j) in H[10]:
   assert v[i]>=0 and v[j]>=0
   a0=add(a0,add(mul(U[v[i]],root[v[j]]),mul(U[v[j]],root[v[i]])),c)
   a1=add(a1,add(mul(V[v[i]],root[v[j]]),mul(V[v[j]],root[v[i]])),c)
  P=H[11]
 J=[i for i,x in enumerate(v) if x==-1 and ((any(a1) and sig[i]) or any(i in j for c,j in P))]
 vv=v[:]
 for r in product(range(13),repeat=len(J)):
  for i,u in zip(J,r):vv[i]=u
  t=z
  if any(a1):
   for c,x in zip(sig,vv):
    if c:
     if x>=0:t=add(t,root[x],c)
     else:raise Exception("free sigma")
  S=add(a0,mul(a1,t))
  for c,(i,j,k) in P:S=add(S,mul(mul(root[vv[i]],root[vv[j]]),root[vv[k]]),c)
  if any(S):C[(mode,kind,'reject')]+=1;continue
  C[(mode,kind,'survive')]+=1;print('open',kind,mode,M,n,*vv,flush=True)
print(dict(C),flush=True)
