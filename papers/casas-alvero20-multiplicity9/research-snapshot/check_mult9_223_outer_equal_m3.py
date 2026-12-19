exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from check_outer_111 import gd
from pivot_lift_unit import UnitRing
from pivot_lift_dd import DDRing
class DDUnit(DDRing,UnitRing):pass
from itertools import product
def run(js,E,theta):
 Y=S.symbols('y:1')
 def cv(p):
  return E.convert(p)
 vv=[E.zero,E.one,*theta];low=[vv[i] for i in js]; X=dict(zip(V,low))
 def ev(poly,extra={}):
  ans=E.zero
  for pw,j in S.Poly(poly,*V,*extra.keys()).terms():
   term=cv(int(j.p)*pow(int(j.q),-1,19)%19)
   for x,n in zip(low+list(extra.values()),pw):term*=x**n
   ans+=term
  return ans
 scale=ev(K)
 if not scale or len({str(vv[i]) for i in set(js)|{0,1}})!=len(set(js)|{0,1}):return
 def vpol(P,x):
  p=S.Poly(P,x)
  return [ev(p.nth(j)) for j in range(p.degree()+1)]
 q=vpol(Q,t)
 def ev_q(z,j=0):
  y=E.zero
  for k in range(len(q)-1,j-1,-1):y=y*z+cv(__import__('math').comb(k,j))*q[k]
  return y
 if any(v and ev_q(v) for v in low):return
 h=vpol(HH,f);fs=gd([E.zero]+q,h,E)
 if len(fs)<=1:return
 if len(fs)>2:
  print(js,'fGCD degree2',str(E.mod),fs,flush=True);return
 f0=-fs[0]/fs[1]
 # Exact-equality branch: the two witnesses 13 and 16 share the selected root (including center if admissible).
 raw=[E.one,*low,f0,low[-1]]
 groups={}
 for k,w in zip((9,10,11,12,13,15,16),raw):groups.setdefault(str(w),[w,[]])[1].append(k)
 def aspoly(w):return S.Poly(S.sympify(str(w),locals={str(E.symbol):E.symbol}),E.symbol,modulus=19)
 def vec(w):return tuple(int(aspoly(w).nth(i))%19 for i in range(E.mod.degree()))
 R=DDUnit(5,vec(scale),tuple(int(E.mod.nth(i)) for i in range(E.mod.degree()+1)))
 branches=[({},[])]
 for z,ks in groups.values():
  m=next((j for j in range(11) if ev_q(z,j)),0)
  N=[]
  for v in product(range(m+1),repeat=len(ks)) if not z else product(range(1,m+1),repeat=len(ks)):
   # Positive labels designate distinct actual roots, zero is the exact center.
   ids=sorted(set(v)-{0})
   if ids!=list(range(1,len(ids)+1)):continue
   if 13 in ks and v[ks.index(13)]!=v[ks.index(16)]:continue
   if len(ids)>1 and any(v.index(i)>v.index(i+1) for i in range(1,len(ids))):continue
   for w,roots in branches:N.append(({**w,**{k:len(roots)+i-1 if i else None for k,i in zip(ks,v)}},roots+[vec(z)]*len(ids)))
  branches=N
 for W,roots in branches:
  if len(roots)==1:print(js,'3-witness',flush=True);continue
  pairs=[(i,j) for i in range(len(roots)) for j in range(i+1,len(roots)) if roots[i]==roots[j]]
  R.pairs=pairs
  try:r=R.reject(223,W,[1]*len(roots),roots,[7]+[10]*len(roots)+[9]*len(pairs),7,9)
  except StopIteration:r='singular'
  except AssertionError:r='initial or carry'
  print(js,E.mod.degree(),list(map(str,low)),str(f0),W,r,flush=True)
  if r=='singular':print('DETAIL',W,roots,pairs,vec(scale),R.pol,flush=True)

from glob import glob
for fn in glob('223-outer-native-good-*-equal.gb.lex'):
 js=tuple(map(int,fn.split('-')[-2]))
 y,z=S.symbols('y:2')
 L=S.sympify(open(fn).read(),locals={'y0':y,'y1':z})
 for ff,_ in S.Poly(L[-1],z,modulus=19).factor_list()[1]:
  J=S.groebner([ff.as_expr(),*L[:-1]],y,z,modulus=19)
  G=J.polys[0].as_expr()
  if ff.degree()==1:
   zz=-int(ff.monic().TC())%19
   for f0,_ in S.Poly(G,y,modulus=19).factor_list()[1]:
    E=MonogenicFiniteExtension(f0.monic());run(js,E,[E.convert(y),E.convert(zz)])
  else:
   if G.coeff(y)!=1 or S.degree(G,y)!=1:
    print(js,'need extension',ff.degree(),flush=True);continue
   E=MonogenicFiniteExtension(ff.monic());run(js,E,[E.convert(y-G),E.convert(z)])
