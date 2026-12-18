# line-all-even cones over translates of S_8: S = {k*(p+t, 1)}
import itertools, sys, time, math
from lae_cone import line_ok, S8, S10
ks=int(sys.argv[1]); B=int(sys.argv[2]); T=int(sys.argv[3]); BASE={"S8":S8,"S10":S10}[sys.argv[4] if len(sys.argv)>4 else "S8"]
vals=[v for v in range(-B,B+1) if v]
t0=time.time(); found=0
for tx in range(-T,T+1):
    for ty in range(-T,T+1):
        base=[(x+tx,y+ty) for x,y in BASE]
        for K in itertools.combinations(vals,ks):
            if K[-1]<=0 or abs(K[0])>K[-1]: continue
            g=0
            for k in K: g=math.gcd(g,abs(k))
            if g!=1: continue
            S=[(k*x,k*y,k) for k in K for (x,y) in base]
            if line_ok(S): found+=1; print('FOUND t',(tx,ty),'K',K,flush=True)
print('ks',ks,'B',B,'T',T,'found',found,'t %.1f'%(time.time()-t0),flush=True)
