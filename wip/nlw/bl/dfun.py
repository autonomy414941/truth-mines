# Leading order (c->infinity) functional for a crossing: D = <|grad b|^2 (Lap b - 1)>, b = sum over directions of 1D profiles,
# each direction must satisfy Lap b_dir > -g (no shock before the horizon, g<1).
import numpy as np, sys
from scipy.optimize import minimize
def modes(Nx,Ny,glide):
    return [(n,m) for n in range(1,Nx+1) for m in range(0,Ny+1) if (not glide) or (n+m)%2==0]
from math import gcd
def run(q,Nx,Ny,glide,g,seed,nx=48,ny=48):
    ms=modes(Nx,Ny,glide); x=np.arange(nx)*2*np.pi/nx; y=np.arange(ny)*2*np.pi/ny; X,Y=np.meshgrid(x,y,indexing='ij')
    C=np.array([np.cos(n*X)*np.cos(m*Y) for n,m in ms]); Gx=np.array([-n*np.sin(n*X)*np.cos(m*Y) for n,m in ms]); Gy=np.array([-m*q*np.cos(n*X)*np.sin(m*Y) for n,m in ms])
    L=np.array([-(n*n+(m*q)**2) for n,m in ms])
    dirs={}
    for i,(n,m) in enumerate(ms):
        d=gcd(n,m); dirs.setdefault((n//d,m//d),[]).append((i,d))
    th=np.linspace(0,np.pi,41)
    rows=[]
    for key,l in dirs.items():
        # b cos(nx)cos(my) = b/2 [cos(nx+my)+cos(nx-my)] for m>0 : each direction amplitude b/2
        R=np.zeros((len(th),len(ms)))
        for i,d in l: R[:,i]=L[i]*np.cos(d*th)*(0.5 if ms[i][1]>0 else 1.)
        rows.append(R)
    R=np.vstack(rows)
    def f(b):
        gx=np.tensordot(b,Gx,1); gy=np.tensordot(b,Gy,1); lap=np.tensordot(b*L,C,1); g2=gx**2+gy**2
        N=np.mean(g2*lap); Q=np.mean(g2)
        dN=np.array([np.mean(2*(gx*Gx[i]+gy*Gy[i])*lap+g2*L[i]*C[i]) for i in range(len(ms))]); dQ=np.array([2*np.mean(gx*Gx[i]+gy*Gy[i]) for i in range(len(ms))])
        return -N/Q, -(dN/Q-N*dQ/Q**2)
    rng=np.random.default_rng(seed); best=None
    for t in range(6):
        b0=-np.abs(rng.normal(size=len(ms)))/(-L)*g/len(ms)**.5
        r=minimize(f,b0,jac=True,method='SLSQP',constraints=[{'type':'ineq','fun':lambda b:R@b+g,'jac':lambda b:R}],options={'maxiter':400,'ftol':1e-10})
        if best is None or r.fun<best.fun: best=r
    return -best.fun,best.x,ms
if __name__=="__main__":
    for glide in (True,False):
        for (Nx,Ny) in ((2,1),(2,2),(3,3),(4,4)):
            out=[]
            for q in (.5,.8,1.,1.3,1.7,2.2,3.):
                v,b,ms=run(q,Nx,Ny,glide,1.,1); out.append((round(v,3)))
            print("glide" if glide else "full ",Nx,Ny,"max cubic/quad at g=1 for q=.5,.8,1,1.3,1.7,2.2,3:",out,flush=True)
