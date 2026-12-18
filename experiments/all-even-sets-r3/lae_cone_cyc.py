# numeric search: line-all-even cones over cyclotomic planar all-even bases, apex over special points
import itertools, sys, math, time
import numpy as np
def base(n,J): return [np.array([math.cos(2*math.pi*j/n), math.sin(2*math.pi*j/n)]) for j in J]
def line_count_parities(S, tol=1e-7):
    S=np.array(S); m=len(S); bad=0; seen=[]
    for i in range(m):
        for j in range(i+1,m):
            d=S[j]-S[i]; d=d/np.linalg.norm(d)
            if d[np.argmax(np.abs(d))]<0: d=-d
            if any(np.linalg.norm(d-e)<1e-9 for e in seen): continue
            seen.append(d)
            R=S-np.outer(S@d,d)
            # count distinct rows
            keys=set(tuple(np.round(r/tol).astype(np.int64)) for r in R)
            # rounding can split near-equal; refine by clustering
            reps=[]
            for r in R:
                if not any(np.linalg.norm(r-q)<1e-6 for q in reps): reps.append(r)
            if len(reps)%2: return False
    return True
n=int(sys.argv[1]); J=[int(x) for x in sys.argv[2].split(',')]; ks=int(sys.argv[3]); B=int(sys.argv[4])
P=base(n,J)
# candidate apex projections: centre, base points, midpoints of base pairs
cands=[np.zeros(2)]+P+[(a+b)/2 for a,b in itertools.combinations(P,2)]
vals=[v for v in range(-B,B+1) if v]
t0=time.time(); found=0
for ci,c in enumerate(cands):
    Q=[p-c for p in P]
    for K in itertools.combinations(vals,ks):
        if K[-1]<=0 or abs(K[0])>K[-1]: continue
        g=0
        for k in K: g=math.gcd(g,abs(k))
        if g!=1: continue
        S=[np.array([k*q[0],k*q[1],k]) for k in K for q in Q]
        if line_count_parities(S):
            found+=1; print('FOUND apex',ci,'K',K,'|S|',len(S),flush=True)
print('n',n,'J',J,'ks',ks,'B',B,'found',found,'t %.1f'%(time.time()-t0),flush=True)
