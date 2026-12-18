import os
import random, subprocess, sys
def rand_regular(n, d, rng):
    while True:
        stubs=[v for v in range(n) for _ in range(d)]; rng.shuffle(stubs)
        E=set(); ok=True
        for i in range(0,len(stubs),2):
            u,v=stubs[i],stubs[i+1]
            if u==v or (min(u,v),max(u,v)) in E: ok=False; break
            E.add((min(u,v),max(u,v)))
        if ok: return sorted(E)
def batch(n, d, cnt, seed):
    rng=random.Random(seed); L=[]
    for _ in range(cnt):
        E=rand_regular(n,d,rng)
        arcs=[(u,v) if rng.random()<0.5 else (v,u) for u,v in E]
        L.append(f"3 {n} {len(arcs)} "+" ".join(f"{u} {v}" for u,v in arcs))
    return L
if __name__=="__main__":
    n=int(sys.argv[1]); cnt=int(sys.argv[2]); seed=int(sys.argv[3])
    L=batch(n,5,cnt,seed)
    out=subprocess.run(['./bin/fask','2000000'],input="\n".join(L)+"\n",capture_output=True,text=True).stdout.split("\n")
    from collections import Counter
    c=Counter(o.split()[0] for o in out if o)
    print(n, dict(c), flush=True)
    for i,o in enumerate(out):
        if o and not o.startswith('SAT'): print("HARD", L[i])
