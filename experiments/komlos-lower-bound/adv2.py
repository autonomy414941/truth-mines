import numpy as np, random, sys, itertools
sys.path.insert(0,'.')
from potential import minobj, minimal as _m
c = 1+np.sqrt(2)
def covers2(t, P):
    for x in itertools.product([1,-1], repeat=t-1):
        x = (1,)+x
        ok = False
        for cub in P:
            m1 = all(cb==0 or cb==xb for cb,xb in zip(cub,x))
            m2 = all(cb==0 or cb==-xb for cb,xb in zip(cub,x))
            if m1 or m2: ok=True; break
        if not ok: return False
    return True
def minimal2(t, P):
    P=list(P); random.shuffle(P); i=0
    while i < len(P):
        Q=P[:i]+P[i+1:]
        if covers2(t,Q): P=Q
        else: i+=1
    return P
def norm(cub):
    # canonical sign: first nonzero positive
    for v in cub:
        if v!=0: return cub if v>0 else tuple(-u for u in cub)
    return cub
def moves(P,t,rng):
    P=list(P); k=rng.random()
    if k<0.35:
        i=rng.randrange(len(P)); cub=P[i]; free=[j for j in range(t) if cub[j]==0]
        if not free: return None
        j=rng.choice(free); a=list(cub); b=list(cub); a[j]=1; b[j]=-1
        return list(set(P[:i]+P[i+1:]+[norm(tuple(a)),norm(tuple(b))]))
    elif k<0.6:
        i=rng.randrange(len(P)); cub=P[i]; fixed=[j for j in range(t) if cub[j]!=0]
        if len(fixed)<=1: return None
        j=rng.choice(fixed); a=list(cub); a[j]=0
        return minimal2(t, list(set(P[:i]+P[i+1:]+[norm(tuple(a))])))
    else:
        s=rng.randint(2,t); S=rng.sample(range(t),s); cub=[0]*t
        for j in S: cub[j]=rng.choice([1,-1])
        Q=list(set(P+[norm(tuple(cub))]))
        i=rng.randrange(len(P)); Q2=[x for x in Q if x!=P[i]]
        if covers2(t,Q2): return minimal2(t,Q2)
        return None
def tree2(p): return c - np.sqrt(2.0/p)
if __name__=="__main__":
    t=int(sys.argv[1]); iters=int(sys.argv[2]); seed=int(sys.argv[3]); pmax=int(sys.argv[4]); mode=sys.argv[5]
    rng=random.Random(seed); np.random.seed(seed); random.seed(seed)
    P=[norm(tuple([1]+[0]*(t-1)))]  # single row x1: covers everything two-sided
    def score(P):
        v,_=minobj(P,t,0.0,restarts=3)
        return (v - tree2(len(P))) if mode=='adv' else v
    cur=score(P); best=cur
    for it in range(iters):
        Q=moves(P,t,rng)
        if Q is None or len(Q)>pmax or not covers2(t,Q): continue
        s=score(Q)
        if s>=cur-0.003*rng.random():
            P,cur=Q,s
            if s>best+1e-6:
                best=s; v,_=minobj(P,t,0.0,restarts=4); print(f"it{it} p={len(P)} score={s:+.5f} val={v:.5f} tree2={tree2(len(P)):.5f}", sorted(P), flush=True)
    print("final", best)
