"""Off-diagonal kernel K(u,v) = sum_lam (min/max)^lam * F(u)^T Q_lam F(v), Q_lam PSD; diag slack K(u,u)<=1+4u.
Middle normalized to 1; G^(m)(a,b) = m (a-m)(b-m) K(a/m,b/m). Triple eq: sum_m G = 3S."""
import numpy as np, cvxpy as cp, sys
from turn2_feat import S3
def feats(u,E):
    f=np.array([u**e for e in E]); z=np.zeros(len(E))
    return np.concatenate([f,z]) if u<1 else np.concatenate([z,f])
def run(E,lams,span,ntr=600,ndg=300,seed=0):
    rng=np.random.default_rng(seed); n=2*len(E)
    Qs=[cp.Variable((n,n),symmetric=True) for _ in lams]
    rows=[[] for _ in lams]
    for _ in range(ntr):
        l=np.sort(rng.uniform(-span,span,3)); x,y,z=np.exp(l); s=S3(x,y,z)
        for li,lam in enumerate(lams):
            row=np.zeros((n,n))
            for m,a,b in [(x,y,z),(y,x,z),(z,x,y)]:
                ou=(min(a,b)/max(a,b))**lam
                row+=m*(a-m)*(b-m)*ou*np.outer(feats(a/m,E),feats(b/m,E))/s
            rows[li].append((row+row.T)/2)
    res=cp.hstack([sum(cp.sum(cp.multiply(rows[li][t],Qs[li])) for li in range(len(lams)))-1 for t in range(ntr)])
    cons=[Q>>0 for Q in Qs]
    for u in np.exp(rng.uniform(-span,span,ndg)):
        f=feats(u,E); cons.append(sum(f@Q@f for Q in Qs)<=1+4*u)
    pr=cp.Problem(cp.Minimize(cp.norm(res,'inf')),cons); pr.solve(solver='CLARABEL')
    return pr.status,pr.value,[Q.value for Q in Qs]
if __name__=='__main__':
    E=[float(eval(t)) for t in sys.argv[1].split(',')]
    lams=[float(eval(t)) for t in sys.argv[2].split(',')]
    st,v,Qs=run(E,lams,float(sys.argv[3]))
    print(sys.argv[1],'|',sys.argv[2],st,v)
