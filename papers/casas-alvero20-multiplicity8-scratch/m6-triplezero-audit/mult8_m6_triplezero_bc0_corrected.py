from itertools import product,combinations
from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
import sympy as S
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=HasseDDRing(2*self.e,self.K,self.pol,precision=20)').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
mask=447;ks=[8,9,10,11,12,13,15,16]
t=S.symbols('t')
Q=S.Poly(2*t**8+t**3+16,t,modulus=19)
out=Counter()
for pol,m in Q.factor_list()[1]:
 d=pol.degree();R=HasseDDRing(5,7,tuple(int(pol.nth(i)) for i in range(d+1)),precision=20)
 O=R.one[:d];Z=R.zero[:d];g=(-int(pol.nth(0))%19,) if d==1 else (0,1)+Z[2:]
 one=O
 def hh(u,w):
  R.pairs=[];R.hasse_mark=None
  V=[O,O,g,u,w]
  return R.digit(R.evaluation(mask,dict(zip(ks,[0,None,None,1,None,3,2,4])),[R.monomial(r,0) for r in V],[1,1,1,2,2],8)[0],7)
 b=hh(Z,Z);a=R.fadd(hh(O,Z),b,-1)
 assert any(a) and R.fadd(hh(Z,O),b,-1)==R.fadd(Z,a,-1)
 delta=R.fmul(R.fadd(Z,b,-1),R.finv(a));assert any(delta)
 for i,j,k in product((0,1,7,11),repeat=3):
  if j==k or not (j or k):continue
  if pow(i,3,19) not in (0,1) or pow(j,3,19) not in (0,1) or pow(k,3,19) not in (0,1):continue
  scale=R.fmul(delta,R.finv(((j-k)%19,)+Z[1:]))
  rs=lambda u:None if u==0 else (R.fmul(scale,(u,)+Z[1:]),2)
  A=(O,1);G=(g,1)
  rep=[A,None,None,A,rs(i),rs(j),G,rs(k)]
  if not any(v is not None and v[1]==2 for v in rep):continue
  if R.fadd(hh(Z,Z),R.fmul(a,delta))!=Z:raise AssertionError
  def visit(n,L,C):
   if n==len(rep):yield L;return
   u=rep[n]
   if u is None:yield from visit(n+1,L+[None],C);return
   v=C.get(u,0)
   bound=2 if u==A else 1
   for z in range(min(bound,v+1)):yield from visit(n+1,L+[(u,z)],{**C,u:max(v,z+1)})
  for L in visit(0,[],{}):
   U=list(dict.fromkeys(x for x in L if x is not None));v=[r for (r,w),j0 in U];w=[w for (r,w),j0 in U]
   W={k0:U.index(h) if h is not None else None for k0,h in zip(ks,L)}
   R.pairs=[(i0,j0) for i0,j0 in combinations(range(len(v)),2) if (v[i0]==v[j0] and w[i0]==w[j0]) or w[i0]==w[j0]==2]
   R.hasse_mark=W[8];o=[7]+[11]*len(w)+[12 if w[i]==2 else 10 for i,j in R.pairs]+[10]
   if any(any(R.digit(z,k0)) for z,P in zip(R.evaluation(mask,W,[R.monomial(r,0) for r in v],w,8),o) for k0 in range(P+1)):
    out['initial']+=1;continue
   try:
    z=rk(R,mask,W,w,v,o,5,8)
    if z=='not-singular':z=R.reject(mask,W,w,v,o,5,8)
   except (AssertionError,StopIteration):z='engine'
   good=isinstance(z,tuple) and (isinstance(z[0],int) and isinstance(z[1],tuple) or z==(1,2) or z[0]=='half-next' and z[1]==2)
   out['excl' if good else 'open']+=1
   if not good:print('open',pol.as_expr(),i,j,k,L,z,flush=True)
 print('factor',pol.as_expr(),g,a,delta,dict(out),flush=True)

