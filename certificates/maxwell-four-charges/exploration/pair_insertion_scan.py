# Real critical points of Phi = mu*H2 + lam*z + al*A3 + be*T3 + nu*H4 (C3v-invariant harmonic polys)
# H2 = r^2-2z^2, A3 = 2z^3-3z r^2, T3 = x^3-3xy^2, H4 = 3r^4-24r^2z^2+8z^4
import numpy as np, sys, itertools
def grad_hess(P, mu, lam, al, be, nu):
    x,y,z=P[:,0],P[:,1],P[:,2]; r2=x*x+y*y
    gx=mu*2*x + al*(-6*z*x) + be*(3*x*x-3*y*y) + nu*(12*r2*x - 48*x*z*z)
    gy=mu*2*y + al*(-6*z*y) + be*(-6*x*y) + nu*(12*r2*y - 48*y*z*z)
    gz=mu*(-4*z) + lam + al*(6*z*z-3*r2) + nu*(-48*r2*z+32*z**3)
    H=np.zeros((len(x),3,3))
    H[:,0,0]=2*mu - 6*al*z + 6*be*x + nu*(12*r2+24*x*x-48*z*z)
    H[:,1,1]=2*mu - 6*al*z - 6*be*x + nu*(12*r2+24*y*y-48*z*z)
    H[:,2,2]=-4*mu + 12*al*z + nu*(-48*r2+96*z*z)
    H[:,0,1]=H[:,1,0]=-6*be*y + nu*24*x*y
    H[:,0,2]=H[:,2,0]=-6*al*x - 96*nu*x*z
    H[:,1,2]=H[:,2,1]=-6*al*y - 96*nu*y*z
    return np.stack([gx,gy,gz],1), H
def crit(par, n=4000, seed=0, R=3.0):
    rng=np.random.default_rng(seed)
    P=np.concatenate([rng.normal(size=(n,3))*s for s in (0.1,0.3,1,3)])
    for it in range(80):
        G,H=grad_hess(P,*par)
        try: D=np.linalg.solve(H,G[:,:,None])[:,:,0]
        except np.linalg.LinAlgError:
            H=H+1e-12*np.eye(3); D=np.linalg.solve(H,G[:,:,None])[:,:,0]
        st=np.linalg.norm(D,axis=1); s=np.minimum(1,0.5*(1+np.linalg.norm(P,axis=1))/np.maximum(st,1e-300))
        P=P-s[:,None]*D; P[~np.isfinite(P).all(1)]=1e3
    G,H=grad_hess(P,*par)
    ok=(np.linalg.norm(G,axis=1)<1e-10)&(np.linalg.norm(P,axis=1)<1e3)
    out=[]
    for p in P[ok]:
        if all(np.linalg.norm(p-o)>1e-6 for o in out): out.append(p)
    out=np.array(out)
    if len(out)==0: return 0,0,np.inf,out
    _,H=grad_hess(out,*par); ev=np.linalg.eigvalsh(H)
    mind=np.min(np.abs(ev))
    return len(out), int((ev<0).sum(1).tolist().count(1)), mind, out
if __name__=='__main__':
    be,nu=15/8,3/16
    print('ABK check', crit((5/32,0,0,be,nu))[:3])
    best=[]
    rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 300):
        mu=rng.uniform(-1,1)*rng.choice([0.01,0.1,0.5,2]); lam=rng.uniform(-1,1)*rng.choice([0,0.001,0.01,0.1,1]); al=rng.uniform(-1,1)*rng.choice([0,0.1,0.5,1,3])
        c,i1,md,_=crit((mu,lam,al,be,nu),n=1500,seed=trial)
        best.append((c,md,mu,lam,al))
        if c>=21: print('count',c,'ind1',i1,'min|eig| %.2e'%md,'mu %.4f lam %.5f al %.4f'%(mu,lam,al),flush=True)
    from collections import Counter
    print(Counter(b[0] for b in best))
