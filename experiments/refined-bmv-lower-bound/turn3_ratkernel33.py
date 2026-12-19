# Calibration: same rational-kernel class for E_{3,3} (proved externally by piecewise kernels).
import itertools, sys
from collections import defaultdict
import numpy as np, cvxpy as cp
Kmax=int(sys.argv[1])
D3=[(0,1,2),(1,2,0),(2,0,1),(0,2,1),(2,1,0),(1,0,2)]
def monos(nv,d): return [m for m in itertools.product(range(d+1),repeat=nv) if sum(m)==d]
def mul(p,q):
    out=defaultdict(float)
    for a,ca in p.items():
        for b,cb in q.items(): out[tuple(i+j for i,j in zip(a,b))]+=ca*cb
    return out
s={tuple(1 if i==j else 0 for i in range(3)):1.0 for j in range(3)}
spow=[{(0,)*3:1.0}]
for j in range(Kmax+1): spow.append(mul(spow[-1],s))
Kp=defaultdict(float)
for m in monos(3,3): Kp[m]+=1/10
Kp[(1,1,1)]-=1
T=mul(Kp,spow[Kmax])
blocks=[]; lin=defaultdict(list)
for k in range(Kmax+1):
    for e in (0,1):
        if (3+k-e)%2: continue
        r=(3+k-e)//2
        V=monos(2,r)
        n=len(V); Q=cp.Variable((n,n),symmetric=True); blocks.append(Q)
        for i,a in enumerate(V):
            for j,b in enumerate(V):
                if j<i: continue
                ex=[e+a[0]+b[0],a[1],b[1]]
                sym=defaultdict(float)
                for g in D3:
                    ee=[0]*3
                    for p in range(3): ee[g[p]]=ex[p]
                    sym[tuple(ee)]+=(1 if i==j else 2)/6
                for mo,c in mul(sym,spow[Kmax-k]).items(): lin[mo].append((Q,i,j,c))
cons=[Q>>0 for Q in blocks]
for mo in set(T)|set(lin):
    expr=sum(c*Q[i,j] for (Q,i,j,c) in lin.get(mo,[])) if mo in lin else 0
    cons.append(expr==T.get(mo,0.0))
pr=cp.Problem(cp.Minimize(0),cons)
try: pr.solve(solver='CLARABEL')
except Exception: pr.solve(solver='SCS')
print('(3,3) Kmax',Kmax,[Q.shape[0] for Q in blocks],pr.status)
