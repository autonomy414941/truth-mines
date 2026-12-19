from itertools import product
from pivot_lift import Ring
from weighted_pivot import initial_forms
for d0 in (0,13):
 for I in product((0,1),repeat=4 if not d0 else 2):
  ir=1 if any(I) else None
  roots=[(1,)]+([(0,)] if ir else [])
  W={9:ir if I[0] else None,10:0,11:ir if I[1] else None}
  if d0:
   W.update({14:len(roots),18:0})
   roots.append((d0,))
  else: W.update({14:ir if I[2] else None,18:ir if I[3] else None})
  h,t=initial_forms(551,W,[1]*(len(roots)+1),7,12,9)
  off=min(k[0] for k in h)
  try:r=Ring(7,6).reject(551,W,[1]*len(roots),roots,[off]+[10]*len(roots),5,9)
  except StopIteration:r='singular'
  except AssertionError:r='initial'
  print(d0,I,off,r,flush=True)
