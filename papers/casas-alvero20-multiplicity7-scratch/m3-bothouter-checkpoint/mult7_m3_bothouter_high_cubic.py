from math import comb
from itertools import product
from collections import Counter
from functools import lru_cache
from weighted_pivot import initial_forms
from pivot_lift_hasse_dd import HasseDDRing
data={}
for no,l in enumerate(open('mult7-m3-bothouter-input.in')):
 typ,d,*f=map(int,l.split());P=tuple(f[:d+1]);c=tuple(f[d+1:]);z=(0,)*d;o=(1,*z[1:]);b=o if typ else ((-P[0]%19,) if d==1 else (0,1,*z[2:]))
 root=list(dict.fromkeys((z,o,b,c)))
 data[no]=[root.index(b),root.index(c),root,P]
GS={}
for l in open('mult7-m3-bczero-seed.in').read().splitlines()[1:]:
 m,g,n,*w=map(int,l.split());GS[m]=g
@lru_cache(None)
def setup(mode,M):
 bi,ci,root,F=data[mode];d=len(F)-1;R=HasseDDRing(1,1,F);z=root[0];o=root[1];b=root[bi];c=root[ci]
 add=R.fadd
 @lru_cache(8192)
 def mul(a,b):return R.fmul(a,b)
 def sc(n,x=o):return add(z,x,n)
 def pw(x,n):
  y=o
  for j in range(n):y=mul(y,x)
  return y
 g=GS[M];q1=add(sc(14*g,mul(b,c)),mul(b,b),12*g);q2=sc(-10*g,c)
 K=add(add(sc(5*g),q1,7),q2,16)
 Rb=add(sc(14*g,c),b,24*g);Rc=sc(14*g,b);g4=comb(20,11)//19
 ks=[k for k in range(7,19) if M>>(k-7)&1];n=len(ks);C=[0]*20;V=[[0]*n for _ in C]
 for i in range(18,1,-1):
  if i>=7 and i not in ks:continue
  a=-comb(20,i)//19
  C[i]=(a-sum(comb(j,i)*C[j] for j in range(i+1,19)))%19
  for k in range(n):V[i][k]=(-sum(comb(j,i)*V[j][k] for j in range(i+1,19)))%19
  if i in ks:V[i][ks.index(i)]=((20-i)*a-sum(comb(j,i)*(j-i)*C[j] for j in range(i+1,19)))%19
 for j in range(11,19):g4+=comb(j,11)*C[j]
 g4%=19
 sigma=[sum(comb(j,10)*V[j][i] for j in range(10,19))%19 for i in range(n)]
 D=[]
 for x in root:
  D.append(add(add(add(q1,mul(q2,x),2),sc(3*g,pw(x,2))),mul(K,pw(x,11)),12))
 H=[add(add(sc(10*g),q2,16),K,-11),sc(7,Rb),add(sc(7,Rc),o,-160*g)]
 E=[]
 for j in (bi,ci):
  x=root[j];xm=add(x,o,-1);x2m=add(pw(x,2),o,-1)
  E.append([sc(-1,D[1]),add(D[j] if j==bi else z,mul(Rb,xm)),add(add(D[j] if j==ci else z,mul(Rc,xm)),x2m,-10*g)])
 # E rows must attach their direct derivative to the actual variable, then merge its alias.
 # Even if b=c, keep direct derivative only in the column for that row, not both.
 E=[]
 for loc,j in ((1,bi),(2,ci)):
  x=root[j];xm=add(x,o,-1);x2m=add(pw(x,2),o,-1)
  row=[sc(-1,D[1]),mul(Rb,xm),add(mul(Rc,xm),x2m,-10*g)]
  row[loc]=add(row[loc],D[j]);E.append(row)
 ids=list(dict.fromkeys((1,bi,ci)));ix=[ids.index(j) for j in (1,bi,ci)];kk=len(ids)
 chosen=[0]+[j for j in (1,2) if ix[j] not in ix[:j]]
 T=[H,*E];mat=[]
 for j in chosen:mat.append([z]*kk)
 for h,j in enumerate(chosen):
  for r,v in enumerate(T[j]):mat[h][ix[r]]=add(mat[h][ix[r]],v)
 def solve(b):
  N=[r+[sc(-1,s)] for r,s in zip(mat,b)]
  for j in range(kk):
   i=next(i for i in range(j,kk) if any(N[i][j]));N[i],N[j]=N[j],N[i]
   y=R.finv(N[j][j]);N[j]=[mul(y,x) for x in N[j]]
   for k in range(kk):
    if k!=j:
     y=N[k][j];N[k]=[add(x,mul(y,q),-1) for x,q in zip(N[k],N[j])]
  return [x[-1] for x in N]
 def shifts(s):
  q21=add(sc(-55*g4,pw(c,2)),mul(s,c),-10)
  q11=add(add(sc(-165*g4,pw(b,3)),mul(s,pw(b,2)),-45),mul(q21,b),-9)
  def Y(x):
   return add(add(add(add(mul(K,pw(x,13)),mul(s,pw(x,3))),sc(g4,pw(x,4))),mul(q11,x)),mul(q21,pw(x,2)))
  huy=add(add(add(sc(6*g4),K,-1),s,5),add(sc(7,q11),q21,16))
  y=[Y(x) for x in root]
  r=solve([[huy,add(y[bi],y[1],-1),add(y[ci],y[1],-1)][i] for i in chosen]);a1,b1,c1=[r[j] for j in ix]
  q1d=add(mul(Rb,b1),mul(Rc,c1));shifts=[z]
  for j,x in enumerate(root[1:],1):
   xm=add(x,o,-1);x2m=add(pw(x,2),o,-1)
   S=add(add(add(y[1],y[j],-1),mul(D[1],a1)),mul(q1d,xm),-1)
   S=add(S,mul(c1,x2m),10*g)
   dj=mul(S,R.finv(D[j]));shifts.append(dj)
   if j in ids:assert dj==r[ids.index(j)]
  return shifts
 U=shifts(z);V=[add(y,x,-1) for x,y in zip(U,shifts(o))]
 H,_=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(n+1),9,12,7)
 PP={10:[],11:[],12:[]}
 for (w,t,e),v in H.items():
  if w in PP:
   assert t==1 and sum(e)==w-9 and e[-1]==0
   PP[w].append((v,[i for i,n in enumerate(e) for _ in range(n)]))
 return R,root,ks,PP,sigma,U,V,mul
from sys import argv
for row in open(argv[1]):
 if not row.startswith('layout '):continue
 _,mode,M,n,*v=row.split();mode,M,n=map(int,(mode,M,n));v=list(map(int,v))
 if v.count(-1)!=1 or max(v)>=len(data[mode][2]):
  print('not-univariate',mode,M,v);continue
 R,root,ks,H,sig,U,V,mul=setup(mode,M);z=root[0];o=root[1];add=R.fadd
 def sc(n,x=o):return add(z,x,n)
 i=v.index(-1)
 a0=a1=z
 for c,(j,k) in H[11]:
  assert v[j]>=0 and v[k]>=0
  a0=add(a0,add(mul(U[v[j]],root[v[k]]),mul(U[v[k]],root[v[j]])),c)
  a1=add(a1,add(mul(V[v[j]],root[v[k]]),mul(V[v[k]],root[v[j]])),c)
 def evaluate(x):
  r=[root[j] if j>=0 else x for j in v]
  t=z
  for c,a in zip(sig,r):t=add(t,a,c)
  u=add(a0,mul(a1,t))
  for c,(j,k,l) in H[12]:u=add(u,mul(mul(r[j],r[k]),r[l]),c)
  return u
 # Newton divided-difference expansion at 0,1,2,3.
 vals=[evaluate(sc(j)) for j in range(4)]
 P=[z]*4;basis=[1]
 for j in range(4):
  for k,c in enumerate(basis):P[k]=add(P[k],vals[0],c)
  vals=[sc(pow(j+1,-1,19),add(y,x,-1)) for x,y in zip(vals,vals[1:])]
  basis=[((basis[k-1] if k else 0)-j*(basis[k] if k<len(basis) else 0))%19 for k in range(len(basis)+1)]
 bi,ci,_,_=data[mode];b=root[bi];c=root[ci];q1=add(sc(14,mul(b,c)),mul(b,b),12);q2=sc(-10,c)
 K=add(add(sc(5),q1,7),q2,16);q0=add(add(sc(-6),q1,-8),q2,-17)
 Q=[q0,q1,q2,o]+[z]*8+[K]
 def norm(X):
  while X and not any(X[-1]):X.pop()
  return X
 def rem(x,y):
  x=x[:];iv=R.finv(y[-1])
  while len(x)>=len(y):
   k=len(x)-len(y);r=mul(x[-1],iv)
   for j,c in enumerate(y):x[j+k]=add(x[j+k],mul(c,r),-1)
   norm(x)
  return x
 X,Y=Q,norm(P)
 while Y:X,Y=Y,rem(X,Y)
 print(mode,M,'centre',any(P[0]) if P else False,'gcd-degree',len(X)-1,'pdeg',len(P)-1)
