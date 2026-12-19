from math import comb
from itertools import combinations,product
from m5_native_ring import FastExt
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
P=(7,9,1);K=(8,11);O=(1,0);Z=(0,0);a=(0,1);c=(2,10)
r=FastExt(6,K,P,precision=7)
add,mul=r.fadd,r.fmul
def sc(k,x):return add(Z,x,k)
def pw(x,k):
 u=O
 for _ in range(k):u=mul(u,x)
 return u
def calculate(x,j):
 z=sc(-8*j,pw(x,12));z=add(z,pw(x,j));return add(z,sc(8*j-1,O))
def M(j):return add(sc(comb(7+j,7),pw(a,j)),sc(8*j-1,O))
D=add(mul(calculate(a,1),M(2)),mul(calculate(a,2),M(1)),-1)
q={6:sc(-1,O),5:sc(13,O),4:add(sc(2,pw(a,2)),sc(-4,a)),3:add(sc(-2,O),add(sc(-3,pw(a,2)),sc(6,a)))}
R=T=Z
for j,x in q.items():R=add(R,mul(calculate(a,j),x));T=add(T,mul(M(j),x))
q[1]=mul(add(mul(T,calculate(a,2)),mul(R,M(2)),-1),r.finv(D));q[2]=mul(add(mul(M(1),R),mul(calculate(a,1),T),-1),r.finv(D))
q[0]=sc(-1,K)
for j in range(1,7):q[0]=add(q[0],q[j],-1)
q[12]=K
def ordat(u):
 for k in range(13):
  v=Z
  for j,z in q.items():
   if j>=k:v=add(v,sc(comb(j,k),mul(z,pw(u,j-k))))
  if v!=Z:return k
 raise AssertionError
raw=[a,O,c,O,a,O,O];ks=[7,8,9,10,11,12,16]
def pals(n,m,k=0):
 if n==0:yield ();return
 for i in range(min(m,k+1)):
  for tail in pals(n-1,m,max(k,i+1)):yield(i,)+tail
vals=list(dict.fromkeys(raw));ids=[[j for j,x in enumerate(raw) if x==v] for v in vals];ms=[ordat(x) for x in vals];print('multiplicities',ms,flush=True)
for pats in product(*(pals(len(J),m) for J,m in zip(ids,ms))):
 tags=[(x,0) for x in raw]
 for J,L in zip(ids,pats):
  for j,i in zip(J,L):tags[j]=(raw[j],i)
 uni=list(dict.fromkeys(tags));W={k:uni.index(t) for k,t in zip(ks,tags)}
 R=FastExt(6,K,P,precision=7);R.hasse_mark=W[7];R.pairs=[(i,j) for i,j in combinations(range(len(uni)),2) if uni[i][0]==uni[j][0]]
 F=lambda V:R.evaluation(575,W,V,[1]*len(uni),7)
 V=[R.monomial(t,0) for t,j in uni];off=[7]+[12]*len(uni)+[11]*(1+len(R.pairs))
 for n in range(1,10):
  if any(any(R.digit(y,j)) for y,i in zip(F(V),off) for j in range(i+n)):
   print('leading',pats,n,flush=True);break
  B=[R.digit(y,i+n) for y,i in zip(F(V),off)];J=[]
  for j in range(len(uni)):
   U=V[:];U[j]=R.add(U[j],R.monomial(O,n))
   J.append([R.fadd(R.digit(y,i+n),w,-1) for y,i,w in zip(F(U),off,B)])
  I,C,A=solve(R,list(map(list,zip(*J))),B)
  if len(I)!=len(uni) or C is None:
   print('lift',pats,n,len(I),len(uni),'inconsistent' if C is None else 'partial',flush=True);break
  V=[R.add(v,R.monomial(u,n)) for v,u in zip(V,C)]
 else:print('OPEN',pats,flush=True)
