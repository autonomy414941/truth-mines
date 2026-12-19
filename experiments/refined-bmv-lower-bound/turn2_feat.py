"""Feature-kernel certificate with diagonal slack.
K(u,v) = F(u)^T Q F(v) off-diagonal (Q PSD), with K(u,u) <= 1+4u (slack allowed), middle normalized to 1.
F(u) = [1_{u<1} u^e (e in E); 1_{u>1} u^e (e in E)].
Triple equation: sum_m m (o1-m)(o2-m) K(o1/m,o2/m) = 3S(x,y,z) for x<y<z.
"""
import numpy as np, cvxpy as cp, sys, itertools
def S3(x,y,z):
    p1=x+y+z; p2=x*y+y*z+z*x; p3=x*y*z
    return p1**3-2*p1*p2-9*p3
def feats(u,E):
    f=np.array([u**e for e in E])
    z=np.zeros(len(E))
    return np.concatenate([f,z]) if u<1 else np.concatenate([z,f])
def run(E,span=8.0,ntr=400,ndg=200,seed=0,eqtol=None):
    rng=np.random.default_rng(seed)
    n=2*len(E); Q=cp.Variable((n,n),symmetric=True)
    rows=[]; rhs=[]
    for _ in range(ntr):
        l=np.sort(rng.uniform(-span,span,3)); x,y,z=np.exp(l)
        s=S3(x,y,z); row=np.zeros((n,n))
        for m,a,b in [(x,y,z),(y,x,z),(z,x,y)]:
            fa=feats(a/m,E); fb=feats(b/m,E)
            row+=m*(a-m)*(b-m)*np.outer(fa,fb)/s
        rows.append((row+row.T)/2); rhs.append(1.0)
    cons=[Q>>0]
    res=cp.hstack([cp.sum(cp.multiply(R,Q))-1 for R in rows])
    for u in np.exp(rng.uniform(-span,span,ndg)):
        f=feats(u,E); cons.append(f@Q@f<=1+4*u)
    if eqtol is None:
        cons.append(res==0); obj=cp.Minimize(0)
    else:
        obj=cp.Minimize(cp.norm(res,'inf'))
    pr=cp.Problem(obj,cons); pr.solve(solver='CLARABEL')
    return pr.status,pr.value,Q.value
if __name__=='__main__':
    E=[float(eval(t)) for t in sys.argv[1].split(',')]
    st,v,Qv=run(E,span=float(sys.argv[2]),eqtol=(None if len(sys.argv)<4 else 1))
    print(E,st,v)
    if Qv is not None: np.set_printoptions(precision=4,suppress=True,linewidth=200); print(Qv); print(np.linalg.eigvalsh(Qv))
