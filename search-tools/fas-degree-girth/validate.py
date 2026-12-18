import sys; sys.path.insert(0, "/tmp/fas")
from faslib import *

# D9 from merged module: fas=5, girth 4, 18 arcs
out = {0:[5,7],1:[0,7],2:[1,3],3:[6,8],4:[2,8],5:[2,6],6:[1,4],7:[3,4],8:[0,5]}
arcs = [(u,v) for u in range(9) for v in out[u]]
print("D9 girth", directed_girth(9, arcs), "arcs", len(arcs))
f, F = fas_exact(9, arcs)
print("D9 fas", f, "verify", verify_fas(9, arcs, F))
sat, col, cyc = rainbow_sat(9, arcs, 3)
print("D9 rainbow3", sat, "ncycles", len(cyc), verify_rainbow(9,arcs,col,3) if sat else "")
sat4, _, _ = rainbow_sat(9, arcs, 4)
print("D9 rainbow4", sat4, "(expect False: fasd<=18/5<4 must fail)")

# K4,4: find orientation with no rainbow 4-coloring (Wu-Peng: fasd(4,4)=3)
import random
random.seed(1)
edges = [(i, 4+j) for i in range(4) for j in range(4)]
found = 0
for t in range(300):
    arcs = [e if random.random()<0.5 else (e[1],e[0]) for e in edges]
    if directed_girth(8, arcs) < 4: continue
    sat, col, cyc = rainbow_sat(8, arcs, 4, timeout=30)
    if sat is False:
        print(f"K44 trial {t}: UNSAT rainbow4, girth {directed_girth(8,arcs)} arcs={arcs}")
        sat3, col3, _ = rainbow_sat(8, arcs, 3, timeout=30)
        print("  rainbow3:", sat3)
        found += 1
        if found >= 2: break
print("K44 counterexamples found:", found)
