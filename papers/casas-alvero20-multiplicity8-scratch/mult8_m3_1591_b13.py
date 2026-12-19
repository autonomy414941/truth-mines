import sympy as S
from itertools import product
exec(open('mult8_m3_1591_dig.py').read().split('simple(15')[0])
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0])
x,y=S.symbols('x y')
F2=(8,-2,1);F3=(1,-1,-6,1)
P=S.Poly(S.resultant(sum(c*x**i for i,c in enumerate(F2)),sum(c*(y-x)**i for i,c in enumerate(F3)),x),y,modulus=19).monic()
assert P.degree()==6 and P.is_irreducible
F6=tuple(int(P.nth(i)) for i in range(7))
pool=[(1,i) for i in (0,1,10,13,14,17)]+[(2,i) for i in range(2)]+[(3,i) for i in range(3)]
from math import lcm
data={}
for d,F in [(1,(0,1)),(2,F2),(3,F3),(6,F6)]:
 R=HasseDDRing(8,setup(13,0),F);R.hasse_mark=None
 O=R.one[:d];Z=(0,)*d
 def v(n):return (n%19,*Z[1:])
 def fp(t,n):
  r=O
  while n:
   if n&1:r=R.fmul(r,t)
   t=R.fmul(t,t);n//=2
  return r
 L={(1,i):v(i) for i in (0,1,10,13,14,17,32)};L[(1,32)]=v(13)
 if d!=1:
  t=(0,1,*Z[2:])
  if d==6:
   b=R.fmul(R.fadd(R.fadd(t,fp(t,19**3)),v(2),-1),v(10))
   a=R.fadd(t,b,-1)
  elif d==2:a=t
  else:b=t
  if d%2==0:
   for j in range(2):L[2,j]=fp(a,19**j)
  if d%3==0:
   for j in range(3):L[3,j]=fp(b,19**j)
 data[d]=(R,L)
seen=set()
for u,v in product(pool,repeat=2):
 orbit=lambda j:((u[0],(u[1]+j)%u[0]) if u[0]>1 else u,(v[0],(v[1]+j)%v[0]) if v[0]>1 else v)
 canon=min(orbit(j) for j in range(6))
 if canon in seen:continue
 seen.add(canon);d=lcm(u[0],v[0]);R,L=data[d]
 A=[(1,1),(1,13),(1,0),u,(1,10),v,(1,13)]
 ii=[j for j in range(3,7) if A[j]==(1,13)]
 for gg in product([(1,13),(1,32)],repeat=len(ii)):
  V=A[:]
  for j,k in zip(ii,gg):V[j]=k
  U=sorted(set(V)-{(1,0)});W={k:(U.index(t) if t in U else None) for k,t in zip(ks,V)}
  R.pairs=[(U.index((1,13)),U.index((1,32)))] if (1,13) in U and (1,32) in U else []
  h=[9]+[11]*len(U)+[10]*len(R.pairs);roots=[L[x] for x in U]
  ans=rk(R,s,W,[1]*len(U),roots,h,6,8)
  if ans=='not-singular':ans=R.reject(s,W,[1]*len(U),roots,h,6,8)
  print(d,V,ans,flush=True)
print('end',len(seen),flush=True)
