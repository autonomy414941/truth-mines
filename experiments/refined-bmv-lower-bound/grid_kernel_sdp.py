"""Homogeneous kernel version of the certificate on a geometric grid of ratios r^k, |k| <= N.

Usage: python3 grid_kernel_sdp.py N r {E,EC,VC}
E: target V+2E-3C (feasible in tests); EC: false inequality E >= C (infeasible on wide grids);
VC: Lieb-Thirring tr A^3B^3 >= tr(AB)^3.
"""
import numpy as np, cvxpy as cp, sys, itertools
N=int(sys.argv[1]); r=float(sys.argv[2]); which=sys.argv[3]
def K(x,y,z):
    if which=='E': return x**3+2*x**2*y-3*x*y*z
    if which=='EC': return x**2*y-x*y*z
    if which=='VC': return x**3-x*y*z
def S3(x,y,z): return sum(K(*p) for p in itertools.permutations((x,y,z)))/2   # = 3*Sym
# diagonal: kappa(t,t) = 3S(t,1,1)/(t-1)^2/t ... derive numerically from triple (t*m... ) use m=1: triple {1,t,t}: middle 1, a=b=t
def dg(t): 
    if abs(t-1)<1e-12: return None
    return S3(1.0,t,t)/((t-1)**2*1.0)
n=2*N+1; u=r**np.arange(-N,N+1)
d=np.array([dg(t) if abs(t-1)>1e-12 else 1.0 for t in u])
if (d<=0).any(): print('nonpositive diagonal -> infeasible'); sys.exit()
C=cp.Variable((n,n),symmetric=True)
cons=[C>>0]+[C[i,i]==1 for i in range(n) if i!=N]
eqs=[]
for a,b,c in itertools.combinations(range(N+1),3):   # distinct
    x,y,z=r**a,r**b,r**c; sc=z**3
    rhs=0
    for (m,o1,o2,em,e1,e2) in [(y,x,z,b,a,c),(x,y,z,a,b,c),(z,x,y,c,a,b)]:
        coef=m*(o1-m)*(o2-m)*np.sqrt(d[e1-em+N]*d[e2-em+N])/sc
        rhs=rhs+coef*C[e1-em+N,e2-em+N]
    eqs.append(rhs==S3(x,y,z)/sc)
prob=cp.Problem(cp.Minimize(0),cons+eqs)
prob.solve(solver='CLARABEL')
print(which,N,r,'span',r**N,prob.status)
