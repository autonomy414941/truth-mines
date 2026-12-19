# Rational-kernel certificate for E_{5,5} valid for ALL spectra (dimension-free):
#   G(x;y,z) = sum_k s^{-k} x^{e_k} v_k(x,y)^T Q_k v_k(x,z),  s = x+y1+y2+z1+z2 (= total of the 5-cycle),
# Q_k psd, v_k = monomials of degree r_k in (x,y1,y2), e_k + 2 r_k = 5 + k.
# Need: D5-symmetrisation of G(x1;(x3,x2),(x4,x5)) == h5/126 - x1x2x3x4x5.
import itertools, sys
from math import factorial
from collections import defaultdict
import numpy as np, cvxpy as cp
Kmax=int(sys.argv[1]) if len(sys.argv)>1 else 2
D5=[]
for r in range(5):
    D5.append(tuple((i+r)%5 for i in range(5)))
    D5.append(tuple((r-i)%5 for i in range(5)))
def monos(nv,d): return [m for m in itertools.product(range(d+1),repeat=nv) if sum(m)==d]
def mul(p,q):
    out=defaultdict(float)
    for a,ca in p.items():
        for b,cb in q.items(): out[tuple(i+j for i,j in zip(a,b))]+=ca*cb
    return out
s={tuple(1 if i==j else 0 for i in range(5)):1.0 for j in range(5)}
spow=[{(0,)*5:1.0}]
for j in range(Kmax+1): spow.append(mul(spow[-1],s))
# target K * s^Kmax
Kp=defaultdict(float)
for m in monos(5,5): Kp[m]+=1/126
Kp[(1,1,1,1,1)]-=1
T=mul(Kp,spow[Kmax])
blocks=[]; lin=defaultdict(list)
for k in range(Kmax+1):
    for e in (0,1):
        if (5+k-e)%2: continue
        r=(5+k-e)//2
        V=monos(3,r)   # exponents of (x, y_far, y_near)
        n=len(V); Q=cp.Variable((n,n),symmetric=True); blocks.append(Q)
        for i,a in enumerate(V):
            for j,b in enumerate(V):
                if j<i: continue
                ex=[0]*5; ex[0]=e+a[0]+b[0]; ex[2]+=a[1]; ex[1]+=a[2]; ex[3]+=b[1]; ex[4]+=b[2]
                sym=defaultdict(float)
                for g in D5:
                    ee=[0]*5
                    for p in range(5): ee[g[p]]=ex[p]
                    sym[tuple(ee)]+=(1 if i==j else 2)/10
                for mo,c in mul(sym,spow[Kmax-k]).items(): lin[mo].append((Q,i,j,c))
cons=[Q>>0 for Q in blocks]
allm=set(T)|set(lin)
for mo in allm:
    expr=sum(c*Q[i,j] for (Q,i,j,c) in lin.get(mo,[])) if mo in lin else 0
    cons.append(expr==T.get(mo,0.0))
t=cp.Variable()
cons2=cons+[Q>>t*np.eye(Q.shape[0]) for Q in blocks]
pr=cp.Problem(cp.Maximize(t),cons2+[t<=1])
try: pr.solve(solver='CLARABEL')
except Exception as ex: pr.solve(solver='SCS')
print('Kmax',Kmax,'blocks',[Q.shape[0] for Q in blocks],'constraints',len(allm),pr.status,pr.value)
