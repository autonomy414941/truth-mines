exec(open('check_mult9_143_proj.py').read().split('for idx')[0])
from pivot_lift import Ring
profiles=[(1,b0,-8*d0,d0) for d0 in (1,6) for b0 in (0,-8*d0)]+[(0,1,13,1),(0,1,0,0)]
for js in profiles:
 z=tuple(x%19 for x in js)
 Z=dict(zip(U,z))
 q=S.Poly(P.subs(l,0).subs(Z),t,modulus=19)
 Hq=int(ini(H,8).subs({**Z,e:z[-1]}))%19
 def try_case(v,s,K,offs):
  w={}; roots=[]
  for k,x0 in zip((9,10,11,12,16),v):
   if not x0:w[k]=None
   else:
    if x0 not in roots:roots.append(x0)
    w[k]=roots.index(x0)
  for zero_actual in (0,1):
   # Allow all choices of center or the unique simple inner root for zero residues.
   zs=[k for k in w if w[k] is None]
   from itertools import product
   if zero_actual and (not zs or q.eval(0)):continue
   for b in product((0,1), repeat=len(zs)):
    if int(any(b))!=zero_actual:continue
    ww={**w,**{k:len(roots) if i else None for k,i in zip(zs,b)}}
    rr=roots+([0] if any(b) else [])
    try:res=Ring(s,K).reject(143,ww,[1]*len(rr),[(j,) for j in rr],offs(len(rr)),5,9)
    except StopIteration:res='singular'
    except AssertionError:res='initial'
    print(z,v,s,K,b,res,flush=True)
 if z[-1]:
  K=-pow(Hq,-1,19)%19
  try_case((*z,z[-1]),2,K,lambda n:[4]+[6]*n)
 for w0 in range(19):
  if (w0 and q.eval(w0)) or w0==z[-1]:continue
  K=-pow(6*(w0-z[-1])%19,-1,19)%19
  try_case((*z,w0),1,K,lambda n:[2]+[5]*n)
