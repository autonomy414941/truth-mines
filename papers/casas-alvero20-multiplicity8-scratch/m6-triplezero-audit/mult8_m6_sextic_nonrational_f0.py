import json
from math import comb
from itertools import product,combinations
from collections import Counter
from pivot_lift_unit import UnitRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=(UnitRing(2*self.e,self.unit,self.pol,precision=20) if hasattr(self,"unit") else HasseDDRing(2*self.e,self.K,self.pol,precision=20))').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
s=447;ks=[k for k in range(8,19) if s>>(k-8)&1]
count=Counter()
for line in open('mult8-m6-sextic-nonrational-f0-fields.out'):
 d,n,*D=map(int,line.split());F=tuple(D[:d+1]);al=tuple(D[d+1:2*d+1]);data=D[2*d+1:]
 O=(1,)+(0,)*(d-1);Z=(0,)*d
 U=HasseDDRing(1,1,F,precision=20)
 a=U.fadd((18,)+Z[1:],al,3);c0=al;d0=U.fadd(Z,al,4)
 A=[a,0,c0,d0,1,0]
 def v(a):return a if isinstance(a,tuple) else (a%19,*Z[1:])
 def ff(x):return (x,*Z[1:])
 S=HasseDDRing(1,1,F,precision=20)
 P={}
 for i in range(n):m,*r=data[(d+1)*i:(d+1)*(i+1)];P[tuple(r)]=m
 f=v(A[-1]);e=v(A[-2])
 if (f!=Z and P[f]!=1) or (f==Z and Z in P):
  print('exceptional low f',A,flush=True);continue
 roots=sorted(set(P)|{Z}); cases=[]
 for g,y in product(roots,repeat=2):
  L=S.fadd(S.fadd(Z,f,11),y,8)
  if L!=Z:
   scale=S.fadd(Z,S.finv(L),-7);cases.append(('rho1',g,y,scale,1,O))
  if y==f:
   X=S.fadd(g,f,-1);Y=S.fadd(e,f,-1)
   Q=S.fadd(S.fadd(Z,S.fmul(X,X),7),S.fmul(Y,Y),-5)
   if Q!=Z:
    K=S.fadd(Z,S.finv(Q),-7);cases.append(('rhohalf',g,y,O,2,K))
 for y in roots:
  if y==f:continue
  scale=S.fadd(Z,S.finv(S.fadd(f,y,-1)),8)
  cases.append(('outerg',O,y,scale,5,v(6)))
 # Keep one Frobenius orbit for each simultaneous pair of higher witnesses.
 def fp(x,n=361):
  y=O
  while n:
   if n&1:y=S.fmul(y,x)
   x=S.fmul(x,x);n//=2
  return y
 seen=set()
 for tag,g,y,scale,m,K in cases:
  pair=(g,y);orb=[]
  for _ in range(d):orb.append(pair);pair=tuple(fp(x) for x in pair)
  key=(tag,min(orb))
  if key in seen:continue
  seen.add(key)
  rep=[v(a) for a in A]+[g,y]
  weight=[2]*6+[1,2] if tag=='outerg' else [1]*8
  def visits(i,L,k):
   if i==8:yield L;return
   x=rep[i];w=weight[i]
   if x==Z and i:yield from visits(i+1,L+[None],k)
   key=(x,w);bound=1 if tag=='outerg' and i==6 else P.get(x,0);a=k.get(key,0)
   for j in range(min(a+1,bound)):
    yield from visits(i+1,L+[(key,j)],{**k,key:max(j+1,a)})
  RR=UnitRing(m,K,F,precision=20) if any(K[1:]) else HasseDDRing(m,K[0],F,precision=20)
  for L in visits(0,[],{}):
   U=list(dict.fromkeys(t for t in L if t is not None));W={k:(U.index(h) if h in U else None) for k,h in zip(ks,L)}
   if len(U)<=1:continue
   rr=[];w=[]
   for (x,a),j in U:w.append(a);rr.append(x if tag=='outerg' and a==1 else S.fmul(x,scale))
   E=[11 if a==1 else 17 for a in w] if tag=='outerg' else [m+6]*len(w)
   RR.pairs=[(i,j) for i,j in combinations(range(len(rr)),2) if rr[i]==rr[j] and w[i]==w[j]]
   RR.hasse_mark=W[8];o=[7 if tag=='outerg' else 2 if tag=='rho1' else 4]+E+[E[i]-w[i] for i,j in RR.pairs]+[E[W[8]]-w[W[8]]]
   try:
    a=rk(RR,s,W,w,rr,o,6,8)
    if a=='not-singular':a=RR.reject(s,W,w,rr,o,6,8)
   except (AssertionError,StopIteration):a='engine'
   good=isinstance(a,tuple) and (isinstance(a[0],int) and isinstance(a[1],tuple) or a==(1,2) or a[0]=='half-next' and a[1]==2)
   count[(tag,good)]+=1
   if not good:print('open',A,tag,F,g,y,L,a,flush=True)
 print('done',A,dict(count),flush=True)
