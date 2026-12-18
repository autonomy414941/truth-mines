# line-all-even cones over a planar all-even base: S = {(k x, k y, k)}
import itertools, sys, time
from cegar import prim, cross
S8=[(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
S10=[(0,0),(0,6),(2,0),(2,1),(2,3),(2,4),(2,5),(3,3),(4,0),(4,6)]
def line_ok(S):
    dirs=set(prim(tuple(b-a for a,b in zip(p,q))) for p,q in itertools.combinations(S,2))
    for d in dirs:
        if len(set(cross(p,d) for p in S))%2: return False
    return True
if __name__=="__main__":
  base={'S8':S8,'S10':S10}[sys.argv[1]]; ks=int(sys.argv[2]); B=int(sys.argv[3])
  vals=[v for v in range(-B,B+1) if v]
  t=time.time(); found=0
  for K in itertools.combinations(vals,ks):
      if K[-1]<=0: continue
      if abs(K[0])>K[-1]: continue          # K -> -K symmetry
      from math import gcd
      g=0
      for k in K: g=gcd(g,abs(k))
      if g!=1: continue
      S=[(k*x,k*y,k) for k in K for (x,y) in base]
      if line_ok(S):
          found+=1; print('FOUND K',K,'|S|',len(S),flush=True)
  print(sys.argv[1:],'found',found,'t %.1f'%(time.time()-t))
