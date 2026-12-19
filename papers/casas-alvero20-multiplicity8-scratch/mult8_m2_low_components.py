from math import comb,prod
from itertools import product
from collections import defaultdict,Counter
import sympy as S
from weighted_pivot import initial_forms,show
from pivot_lift import Ring
x=S.symbols('x')
masks=[299,459,467,523,587,659,739,1043,1219,1227,1283,1299,1563,1595,2027,2035]
for v in (0,1,9):
 P=S.Poly((6-4*v)*x**11+x*x-10*v*x+90*v-45,x,modulus=19)
 terms=P.factor_list()[1];d=1+sum(f.degree()-1 for f,j in terms)
 roots=[(0,)*d];groups=[0]
 def field(a):return (a%19,)+(0,)*(d-1)
 e=1
 for f,j in terms:
  f=f.monic();m=f.degree()
  if m==1:roots.append(field(-int(f.nth(0))));groups.append(0);continue
  R=Ring(1,1,tuple(int(f.nth(i)) for i in range(m+1)))
  u=(0,1)+(0,)*(m-2)
  def pwr(a,n):
   z=R.one[:m]
   while n:
    if n&1:z=R.fmul(z,a)
    a=R.fmul(a,a);n//=2
   return z
  for i in range(m):
   a=pwr(u,19**i)
   roots.append((a[0],)+(0,)*(e-1)+a[1:]+(0,)*(d-e-m+1));groups.append(m)
  e+=m-1
 assert len(roots)==12 if v!=9 else len(roots)==11
 for s in masks:
  ks=[k for k in range(8,19) if s>>(k-8)&1];assert ks[:2]==[8,9]
  h,_=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),9,10,8)
  L=show(h,10);C=[L.get(tuple(int(i==j) for j in range(len(ks)+1)),0) for i in range(len(ks))]
  rr=[[(c*a)%19 for a in r] for c,r in [(C[0],field(1)),(C[1],field(v))]]
  base=tuple((a+b)%19 for a,b in zip(*rr));CO=C[2:];m=len(CO)//2
  def key(c,w):
   return tuple(sum(c0*roots[j][i] for c0,j in zip(c,w))%19 for i in range(d))
  D=defaultdict(list)
  for z in product(range(len(roots)),repeat=m):D[key(CO[:m],z)].append(z)
  N=Counter()
  for u in product(range(len(roots)),repeat=len(CO)-m):
   A=key(CO[m:],u)
   for z in D.get(tuple((-a-b)%19 for a,b in zip(A,base)),[]):
    rr=z+u;gg=sorted(set(groups[i] for i in rr)-{0})
    if any(next(i for i in rr if groups[i]==j)!=groups.index(j) for j in gg):continue
    N[tuple(gg)]+=1
  print(v,s,sum(N.values()),dict(N),flush=True)
