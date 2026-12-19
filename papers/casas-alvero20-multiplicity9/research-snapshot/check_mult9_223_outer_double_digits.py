exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from check_outer_111 import gd
from pivot_lift_unit import UnitRing
from pivot_lift_dd import DDRing
class DDUnit(DDRing,UnitRing):pass
from itertools import product
def run(js,E,low,F0):
 Y=S.symbols('y:1')
 def cv(p):
  return E.convert(p)
 F0=E.convert(F0); X=dict(zip(V,low))
 def ev(poly,extra={}):
  ans=E.zero
  for pw,j in S.Poly(poly,*V,*extra.keys()).terms():
   term=cv(int(j.p)*pow(int(j.q),-1,19)%19)
   for x,n in zip(low+list(extra.values()),pw):term*=x**n
   ans+=term
  return ans
 scale=ev(K)
 if not scale:return
 def vpol(P,x):
  p=S.Poly(P,x)
  return [ev(p.nth(j)) for j in range(p.degree()+1)]
 q=vpol(Q,t)
 def ev_q(z,j=0):
  y=E.zero
  for k in range(len(q)-1,j-1,-1):y=y*z+cv(__import__('math').comb(k,j))*q[k]
  return y
 if any(v and ev_q(v) for v in low):return
 f0=F0
 if f0 and ev_q(f0):return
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
   if 13 in ks and v[ks.index(13)]==v[ks.index(16)]:continue
   if len(ids)>1 and any(v.index(i)>v.index(i+1) for i in range(1,len(ids))):continue
   for w,roots in branches:N.append(({**w,**{k:len(roots)+i-1 if i else None for k,i in zip(ks,v)}},roots+[vec(z)]*len(ids)))
  branches=N
 for W,roots in branches:
  if len(roots)==1:print(js,'3-witness',flush=True);continue
  pairs=[(i,j) for i in range(len(roots)) for j in range(i+1,len(roots)) if roots[i]==roots[j]]
  R.pairs=pairs
  try:r=R.reject(223,W,[1]*len(roots),roots,[6]+[10]*len(roots)+[9]*len(pairs),7,9)
  except StopIteration:r='singular'
  except AssertionError:r='initial or carry'
  print(js,E.mod.degree(),list(map(str,low)),str(f0),W,r,flush=True)
  if r=='singular':print('DETAIL',W,roots,pairs,vec(scale),R.pol,flush=True)

from glob import glob
for fn in sorted(glob('223-outer-native-good-*-double.gb')+glob('223-outer-m4-*-double.gb')):
 lines=open(fn).read().splitlines()
 if lines==['1']:continue
 js=tuple(map(int,fn.split('-')[-2]));n=max(js)-1;X=S.symbols(f'y:{n}')
 rr=S.solve([S.sympify(q.replace('^','**'),locals={str(x):x for x in X}) for q in lines],X)
 if not isinstance(rr,dict):print(js,'unhandled basis',flush=True);continue
 ratios=[0,1]+[int(rr[x].p)*pow(int(rr[x].q),-1,19)%19 for x in X];ls=[ratios[i] for i in js]
 T=S.Poly(Q.subs(dict(zip(V,ls))),t,modulus=19)
 for J,_ in [(S.Poly(t,t,modulus=19),1)]+T.factor_list()[1]:
  E=MonogenicFiniteExtension(J.monic())
  run(js,E,[E.convert(i) for i in ls],t)
