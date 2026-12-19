from itertools import product
from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
s=open('mult7_m2_b12_half_all.py').read()
exec(s[:s.index('def powr')])
M=2255;ks=[7,8,9,10,13,14,18]
C=Counter()
for typ,f,r0,K7,K1 in (('plus',(0,1),[1,0,1,0],8,6),('minus',(0,1),[1,0,18,0],16,3),('II',(16,9,9,1),[1,1,0,1],5,11)):
 d=len(f)-1;Z=(0,)*d;O=(1,*Z[1:]);R=HasseDDRing(1,1,f,precision=3)
 def mul(x,y):return R.fmul(x,y)
 def const(n):return (n%19,*Z[1:])
 def powr(x,k):
  r=O
  for j in range(k):r=mul(r,x)
  return r
 if typ=='II':
  r=(0,1,0);low=[Z,O,r,powr(r,19),powr(r,19**2)]
 else:low=[const(i) for i in (0,1,18,4,15)]
 for labels in product(low,repeat=3):
  linear=R.fadd(R.fadd(R.fadd(Z,const(r0[3]),10),labels[1],16),labels[2],12)
  if any(linear):continue
  V=[const(x) for x in r0]+list(labels)
  ix=list(dict.fromkeys(x for x in V if x!=Z));n=len(ix)
  W=dict(zip(ks,[None if x==Z else ix.index(x) for x in V]));assert ix[0]==O
  for e,K in [(7,K7),(1,K1)]:
   B=HasseDDRing(e,K,f,precision=10);B.pairs=[];B.hasse_mark=0
   P=[B.monomial(r,0) for r in ix]
   j0=W[9]
   off=[e+1]+[e+4+int(typ=='minus' and j==j0) for j in range(1,n)]+[e+3+int(typ!='minus')]
   def ev(P):
    U=[P[0]]+[B.mul(P[0],x) for x in P[1:]]
    yy=B.evaluation(M,W,U,[1]*n,7);H=yy[0];Ea=yy[1];N=yy[-1]
    r=[H]+[B.add(y,Ea,-1) for y in yy[2:-1]]+[N]
    if typ=='minus':
     c2=B.mul(P[j0],P[j0]);Q=B.add(B.one,c2,3);yy=B.mul(P[0],B.monomial(O,1))
     r[j0]=B.add(r[j0],B.mul(B.mul(yy,Q),N),16)
    return r
   ini=[[(k,B.digit(x,k)) for k in range(o+1) if any(B.digit(x,k))] for x,o in zip(ev(P),off)]
   if any(ini):
    C[typ,e,'initial']+=1;print('initial',typ,e,labels,ini,flush=True);continue
   for h in range(1,8):
    b=[B.digit(y,o+h) for y,o in zip(ev(P),off)];E=[]
    for j in range(n):
     Q=P[:];Q[j]=B.add(Q[j],B.monomial(O,h))
     E.append([B.fadd(B.digit(y,o+h),u,-1) for y,o,u in zip(ev(Q),off,b)])
    I,v,_=solve(B,list(map(list,zip(*E))),b)
    if len(I)<n:C[typ,e,'rank']+=1;print('rank',typ,e,labels,h,len(I),n,flush=True);break
    if v is None:C[typ,e,h]+=1;break
    P=[B.add(y,B.monomial(u,h)) for y,u in zip(P,v)]
   else:C[typ,e,'OPEN']+=1;print('OPEN',typ,e,labels,flush=True)
print(dict(C),flush=True)
