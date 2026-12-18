import math
# Pareto front of (U, S) over trees with up to N internal nodes (no constraint on node count, iterate depth)
def prune(pts, grid=4000):
    # keep non-dominated (U >=, S >=); bucket S on log scale to limit size
    pts.sort(key=lambda x: (-x[1], -x[0]))
    out=[]; bestU=-1
    for U,S in pts:
        if U > bestU + 1e-12: out.append((U,S)); bestU=U
    # thin
    if len(out) > grid:
        step = len(out)/grid; out = [out[int(i*step)] for i in range(grid)]
    return out
front = [(0.0, 1.0)]
for depth in range(1, 40):
    new = list(front)
    F = front
    for (u1,s1) in F:
        for (u2,s2) in F:
            S=(s1+s2)/4; new.append((math.sqrt(S)+(u1+u2)/2, S))
    front = prune(new, 600)
    print(depth, len(front), "maxU=%.6f"%max(u for u,s in front))
