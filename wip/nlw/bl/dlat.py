# same functional as dfun.py for time periodic, point symmetric lattice patterns b = sum b_{n,s} cos(n t) phi_s(w)
import numpy as np, sys
from scipy.optimize import minimize
from lattice import lattice
def run(kind,Nt,Ns,g,stag,M=16,seeds=4,power=None):
    wt,k2,V,orbs,(I,J,ix,G)=lattice(kind,M,Ns); nt=4*Nt; t=np.arange(nt)*2*np.pi/nt
    # gradients on the full grid (needed for |grad|^2)
    def grad(orb):
        ph=[2*np.pi*(a*I+b*J)/M for a,b in orb]; kv=[a*G[0]+b*G[1] for a,b in orb]
        return sum(-k[0]*np.sin(p) for k,p in zip(kv,ph))/len(orb)**.5,sum(-k[1]*np.sin(p) for k,p in zip(kv,ph))/len(orb)**.5
    full=np.array([sum(np.cos(2*np.pi*(a*I+b*J)/M) for a,b in o)/len(o)**.5 for o in orbs]); gr=np.array([grad(o) for o in orbs])[:,:,ix]; V=full[:,ix]
    par=[(sum(o[0])%2) for o in orbs]
    ms=[(n,s) for n in range(1,Nt+1) for s in range(Ns) if (not stag) or (n+par[s])%2==0]
    ct=np.array([np.cos(n*t) for n,s in ms]); C=np.array([np.outer(ct[i],V[s]).ravel() for i,(n,s) in enumerate(ms)]); GX=np.array([np.outer(ct[i],gr[s,0]).ravel() for i,(n,s) in enumerate(ms)]); GY=np.array([np.outer(ct[i],gr[s,1]).ravel() for i,(n,s) in enumerate(ms)])
    W=np.outer(np.ones(nt)/nt,wt).ravel(); L=-np.array([k2[s] for n,s in ms])
    # families (n,k)=(j n0, j k0): plane wave amplitude b/2 * 2/sqrt|orb| /2... cos(nt)cos(kw) summed over k and -k -> each travelling wave amplitude b/(2 sqrt|orb|)*2/2
    fam={}
    from math import gcd
    for i,(n,s) in enumerate(ms):
        for (a,b) in orbs[s]:
            d=gcd(gcd(abs(a),abs(b)),n); fam.setdefault((n//d,a//d,b//d),[]).append((i,d,1/len(orbs[s])**.5/1.))
    th=np.linspace(0,np.pi,31); rows={}
    for l in fam.values():
        key=tuple(l)
        if key in rows: continue
        R=np.zeros((len(th),len(ms)))
        for i,d,a in l: R[:,i]+=L[i]*a*np.cos(d*th)
        rows[key]=R
    R=np.vstack(list(rows.values()))
    def f(b):
        gx=b@GX; gy=b@GY; lap=(b*L)@C; g2=gx**2+gy**2; N=W@(g2*lap); Q=W@g2
        dN=(2*(GX*gx+GY*gy)*lap)@W+L*((C*g2)@W); dQ=2*((GX*gx+GY*gy)@W); return -N/Q,-(dN/Q-N*dQ/Q**2)
    best=None; rng=np.random.default_rng(1)
    for _ in range(seeds):
        b0=-np.abs(rng.normal(size=len(ms)))/(-L)*g/len(ms)**.5
        r=minimize(f,b0,jac=True,method='SLSQP',constraints=[{'type':'ineq','fun':lambda b:R@b+g,'jac':lambda b:R}],options={'maxiter':300,'ftol':1e-9})
        if best is None or r.fun<best.fun: best=r
    b=best.x; gx=b@GX; gy=b@GY; Q=W@(gx**2+gy**2)
    return -best.fun,Q,len(ms),b,ms
if __name__=="__main__":
    kind,stag=sys.argv[1],int(sys.argv[2])
    for Nt in (1,2,3):
        print(kind,"staggered" if stag else "","Nt",Nt,"(waves, max ratio at g=1, <|grad b|^2>):",[(o[2],round(o[0],2),round(o[1],2)) for o in (run(kind,Nt,Ns,1.,stag,seeds=2) for Ns in (2,3,4,6))],flush=True)
