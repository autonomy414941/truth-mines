import numpy as np, random, sys, itertools
sys.path.insert(0,'.')
from potential import covers, minimal, minobj, c
def moves(P, t, rng):
    P = list(P); k = rng.random()
    if k < 0.35:
        i = rng.randrange(len(P)); cub = P[i]
        free = [j for j in range(t) if cub[j]==0]
        if not free: return None
        j = rng.choice(free); a=list(cub); b=list(cub); a[j]=1; b[j]=-1
        return P[:i]+P[i+1:]+[tuple(a),tuple(b)]
    elif k < 0.6:
        i = rng.randrange(len(P)); cub = P[i]
        fixed = [j for j in range(t) if cub[j]!=0]
        if not fixed: return None
        j = rng.choice(fixed); a=list(cub); a[j]=0
        Q = P[:i]+P[i+1:]+[tuple(a)]
        return minimal(t, Q)
    else:
        s = rng.randint(1,t); S = rng.sample(range(t), s); cub=[0]*t
        for j in S: cub[j]=rng.choice([1,-1])
        Q = P + [tuple(cub)]
        # remove a random existing row and check coverage
        i = rng.randrange(len(P)); Q2 = Q[:i]+Q[i+1:]
        if covers(t, Q2): return minimal(t, Q2)
        return None
def score(P, t, mode):
    if mode == 'pot':
        v,_ = minobj(P, t, c, restarts=3); return v - c
    else:
        v,_ = minobj(P, t, 0.0, restarts=3); return v - c*(1-1/np.sqrt(len(P)))
if __name__=="__main__":
    t=int(sys.argv[1]); iters=int(sys.argv[2]); mode=sys.argv[3]; seed=int(sys.argv[4]); pmax=int(sys.argv[5])
    rng=random.Random(seed); np.random.seed(seed)
    P=[tuple([1]+[0]*(t-1)), tuple([-1]+[0]*(t-1))]
    cur=score(P,t,mode); best=cur
    for it in range(iters):
        Q=moves(P,t,rng)
        if Q is None or len(Q)>pmax or not covers(t,Q): continue
        s=score(Q,t,mode)
        if s >= cur - 0.002*rng.random():
            P,cur=Q,s
            if s>best+1e-6:
                best=s; print(f"it{it} p={len(P)} score={s:+.5f}", P, flush=True)
    print("final best", best)
