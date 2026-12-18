# positive control for the cone SAT model (same construction as cone.py):
# every line constraint (and violate some plane constraint) when encoded exactly as in cone.py
import itertools
from pycryptosat import Solver
from cegar import cross, dot, prim, odd_constraints
S8=[(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
K=[-16,-9,9,12,16]; R=6
grid=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1)]
var={p:i+1 for i,p in enumerate(grid)}
cand=[((k*p[0],k*p[1],k),var[p]) for p in grid for k in K]
s=Solver(threads=1); nv=[len(grid)]
def add(kind,v):
    key=(lambda q: cross(q,v)) if kind=='line' else (lambda q: dot(q,v))
    cls={}
    for q,x in cand: cls.setdefault(key(q),set()).add(x)
    occ=[]
    for vs in cls.values():
        vs=sorted(vs)
        if len(vs)==1: occ.append(vs[0]); continue
        nv[0]+=1; y=nv[0]; s.add_clause([-y]+vs)
        for x in vs: s.add_clause([y,-x])
        occ.append(y)
    s.add_xor_clause(occ,False)
S=[(k*x,k*y,k) for k in K for (x,y) in S8]
dirs=set(prim(tuple(b-a for a,b in zip(p,q))) for p in S for q in S if p<q)
for d in dirs: add('line',d)
assum=[var[p] if p in S8 else -var[p] for p in grid]
print('all',len(dirs),'line constraints satisfied by S_8:',s.solve(assum)[0])
viol,n=odd_constraints(S,5)
pl=[c for c in viol if c[0]=='plane'][0]; add('plane',pl[1])
print('after adding one odd plane constraint:',s.solve(assum)[0])
