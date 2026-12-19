import numpy as np, cvxpy as cp, sys
from turn2_feat import S3
def mk(spec):
    fs=[]
    for t in spec.split(';'):
        kind,e=t.split(':'); e=float(eval(e))
        if kind=='p': fs.append(lambda u,e=e: u**e)
        elif kind=='s': fs.append(lambda u,e=e: u**e*np.sqrt(1+4*u))
        elif kind=='l': fs.append(lambda u,e=e: u**e*np.log(u))
        elif kind=='q': fs.append(lambda u,e=e: u**e*np.sqrt(4+u))
        elif kind=='r': fs.append(lambda u,e=e: u**e/(1+u))
        elif kind=='h': fs.append(lambda u,e=e: u**e/(1+np.sqrt(u)))
        elif kind=='m': fs.append(lambda u,e=e: u**e*np.log(u)**2)
        elif kind=='g': fs.append(lambda u,e=e: u**e*np.log1p(u))
    return fs
def feats(u,fs):
    f=np.array([g(u) for g in fs]); z=np.zeros(len(fs))
    return np.concatenate([f,z]) if u<1 else np.concatenate([z,f])
def run(fs,span,ntr=500,ndg=300,seed=0):
    rng=np.random.default_rng(seed); n=2*len(fs); Q=cp.Variable((n,n),symmetric=True)
    rows=[]
    for _ in range(ntr):
        l=np.sort(rng.uniform(-span,span,3)); x,y,z=np.exp(l); s=S3(x,y,z); row=np.zeros((n,n))
        for m,a,b in [(x,y,z),(y,x,z),(z,x,y)]:
            row+=m*(a-m)*(b-m)*np.outer(feats(a/m,fs),feats(b/m,fs))/s
        rows.append((row+row.T)/2)
    cons=[Q>>0]
    for u in np.exp(rng.uniform(-span,span,ndg)):
        f=feats(u,fs); cons.append(f@Q@f<=1+4*u)
    res=cp.hstack([cp.sum(cp.multiply(R,Q))-1 for R in rows])
    pr=cp.Problem(cp.Minimize(cp.norm(res,'inf')),cons); pr.solve(solver='CLARABEL')
    return pr.status,pr.value,Q.value
if __name__=='__main__':
    st,v,Q=run(mk(sys.argv[1]),float(sys.argv[2])); print(sys.argv[1],st,v)
