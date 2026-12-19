exec(open('check_mult9_199_proj.py').read().split('for i,y')[0])
from pivot_lift import Ring
from itertools import product
D=S.Poly(-5*t**10-3*t**3+8*t,t,modulus=19)
for f,m in D.factor_list()[1]:
 f=f.monic(); j=f.degree(); pol=tuple(int(f.nth(i)) for i in range(j+1)); R=Ring(7,14,pol)
 if m>1:continue
 ld=tuple(int(S.Poly(t,t,modulus=19).rem(f).nth(i))%19 for i in range(j))
 for I in product((0,1),repeat=3):
  for deta in ((0,1) if not any(ld) else (1,)):
   roots=[R.one[:j]]
   iz=len(roots) if any(I) or (deta and not any(ld)) else None
   if iz is not None:roots.append((0,)*j)
   if not deta:di=None
   elif not any(ld):di=iz
   elif ld==R.one[:j]:di=0
   else:di=len(roots);roots.append(ld)
   W={9:iz if I[0] else None,10:0,11:iz if I[1] else None,15:di,16:iz if I[2] else None}
   # When the two zero-ratio witnesses agree exactly, the weight-eight equation is identically absent.
   off=8 if I[1]!=I[2] else 9
   try: r=R.reject(199,W,[1]*len(roots),roots,[off]+[10]*len(roots),5,9)
   except StopIteration:r='singular'
   except AssertionError:r='initial'
   print(f.as_expr(),I,deta,r,flush=True)
