from itertools import combinations
import sympy as S
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m4_399_cubic.py').read().split('for S in ')[0].replace('from pivot_lift_hasse_dd import HasseDDRing',''))
mask=447;ks=[8,9,10,11,12,13,15,16];t=S.symbols('t')
for f,y in [(None,0),(0,None)]:
 g=13;L=[14,13,9,9,1,f,g,y];U=list(dict.fromkeys(x for x in L if x is not None));W=dict(zip(ks,[U.index(k) if k is not None else None for k in L]))
 J=[j for j,x in enumerate(U) if x!=1];o=[4]+[9]*len(U)
 rows=[];common=None
 for K in (1,2,3,4):
  R=HasseDDRing(3,K,(0,1),precision=20);R.pairs=[];R.hasse_mark=None;V=[R.monomial((i,),0) for i in U]
  def ev(X,j):return [R.digit(q,k+j)[0]*K%19 for q,k in zip(R.evaluation(mask,W,X,[1]*len(U),8),o)]
  def add(V,D,i):
   V=V[:]
   for j,d in zip(J,D):V[j]=R.add(V[j],R.monomial((d,),i))
   return V
  b=ev(V,1)
  M=list(map(list,zip(*[[(u-v)%19 for u,v in zip(ev(add(V,[int(j==i) for j in range(len(J))],1),1),b)] for i in range(len(J))])))
  P,E=reduce([r+[-x] for r,x in zip(M,b)],len(J));assert len(P)==len(J) and all(not r[-1] for r in E[len(J):])
  C=[r[-1]%19 for r in E[:len(J)]]
  if common is None:common=(M,b,C)
  else:assert common==(M,b,C)
  V=add(V,C,1);d=ev(V,2);P,E=reduce([r+[K*x] for r,x in zip(M,d)],len(J))
  rows.append([r[-1]%19 for r in E[len(J):]])
 polys=[]
 for i,a in enumerate(zip(*rows[:3])):
  p0=S.Poly(S.interpolate([(j+1,v) for j,v in enumerate(a)],t),t);p=S.Poly(sum((int(v.p)*pow(int(v.q),-1,19)%19)*t**e[0] for e,v in p0.terms()),t,modulus=19)
  assert int(p.eval(4))%19==rows[3][i]
  polys.append(p)
 print(f,y,U,polys,S.gcd(*polys) if len(polys)==2 else __import__('functools').reduce(S.gcd,polys))

