exec(open('check_mult9_223_inner_profiles.py').read().split('for z in')[0])
from pivot_lift_unit import UnitRing
from pivot_lift import Ring
from itertools import product
kk=[9,10,11,12,13,15,16]
for z in Ps:
 q=S.Poly(P.subs({**Z,**dict(zip(V,z))}),t,modulus=19)
 factors=q.factor_list()[1]
 J=max((J.monic() for J,n in factors),key=lambda p:p.degree())
 assert sum(J0.degree()>1 for J0,n in factors)<=1
 u=tuple(int(J.nth(i)) for i in range(J.degree()+1))
 d0=J.degree(); Base=Ring(5,6,u); O=Base.one[:d0]; zz=(0,)*d0
 def v(i):return (i%19,)+(0,)*(d0-1)
 def powf(z,i):
  w=O
  while i:
   if i%2:w=Base.fmul(w,z)
   z=Base.fmul(z,z);i//=2
  return w
 roots={zz:1}
 for J0,m in factors:
  if J0.degree()==1:roots[v(-int(J0.monic().TC()))]=m
  else:
   t0=(0,1)+(0,)*(d0-2)
   for j in range(d0):roots[powf(t0,19**j)]=m
 low=[v(i) for i in (1,*z)]
 g0=low[-1]
 def profiles(values,outside):
  r=list(zip(kk,values))
  occ={}
  for j,x in r:
   if outside and j==15:continue
   occ.setdefault(x,[]).append(j)
  branches=[({},[O] if outside else [])]
  if outside:branches[0][0][15]=0
  for x,js in occ.items():
   alternatives=[]
   if x==zz:
    for bs in product((0,1),repeat=len(js)) if q.eval(0)==0 else [(0,)*len(js)]:
     alternatives.append((bs,1 if any(bs) else 0))
   elif roots[x]==1:alternatives=[((1,)*len(js),1)]
   else:
    assert roots[x]==2
    alternatives=[(bs,max(bs)) for bs in product((1,2),repeat=len(js)) if bs[0]==1]
   B=[]
   for w,vs in branches:
    for bs,n in alternatives:
     B.append(({**w,**{j:len(vs)+k-1 if k else None for j,k in zip(js,bs)}},vs+[x]*n))
   branches=B
  return branches
 for mode in ('outer','unit','half'):
  for F,G in ([(O,g) for g in roots if g!=g0] if mode=='outer' else [(f,g) for f in roots for g in roots if g!=g0] if mode=='unit' else [(f,g0) for f in roots]):
   ys=low+[F,G]
   if mode=='outer':
    fac=Base.fmul(Base.finv(Base.fadd(G,g0,-1)),v(-7*pow(8,-1,19)))
    e0=5; K=v(6); ht=7; et=15
   elif mode=='unit':
    fac=O; K=Base.fmul(Base.finv(Base.fadd(G,g0,-1)),v(-7*pow(8,-1,19)));e0=1;ht=2;et=6
   else:
    fac=O;e0=2;ht=4;et=7
    p=ini(H,7).subs({a:1,**dict(zip(V,z)),g:z[-1]})
    coef=zz
    for (j,),i in S.Poly(p,f,modulus=19).terms():coef=Base.fadd(coef,Base.fmul(v(int(i)),powf(F,j)))
    if not any(coef):print(z,'higher-cancel',F,flush=True);continue
    K=Base.fmul(Base.finv(coef),v(-7))
   R=UnitRing(e0,K,u)
   for w,vs in profiles(ys,mode=='outer'):
    if mode=='outer':
     vs=[O]+[Base.fmul(x,fac) for x in vs[1:]]
     weights=[1]+[2]*(len(vs)-1);off=[ht,10]+[et]*(len(vs)-1)
    else:weights=[1]*len(vs);off=[ht]+[et]*len(vs)
    try:r=R.reject(223,w,weights,vs,off,5,9)
    except StopIteration:r='singular'
    except AssertionError:r='initial'
    print(z,mode,F,G,w,r,flush=True)
