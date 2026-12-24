# continuation of a crossing solution in (mu, delta, nu, omega) with free wave data.
# usage: cont.py in.npz out_tag tmax  "mu,delta,nu,omega; mu,delta,nu,omega; ..."  [Nt Ns L M hfac]
import sys,time,numpy as np
from latpat import *; from fast import Fast; from solver import model_L
np.set_printoptions(precision=2,suppress=True,linewidth=210)
def lam_table(p,model,par):
    """logarithmic derivative at xi=M of the decaying linear mode on the homogeneous background u0(xi)"""
    mu,de,om=par['mu'],par['delta'],-par['c']; M=p.br[-1]; eta=2*mu*de
    if mu<1e-9: return None
    u0=lambda x:-mu/((1+de*x)*(1-eta)); du0=lambda x:mu*de/((1+de*x)**2*(1-eta))
    keys=sorted({(n,m) for n,m,t in p.modes if m>0}); k2=np.array([p.shk2[m] for n,m in keys]); w=np.array([n*om for n,m in keys])
    def co(x):
        z=np.zeros(1); E,d=model(None,z,z+u0(x),z+du0(x),z,z,np.array([x]),par); H=float(np.ravel(d['lap'])[0]); return float(np.ravel(d['uz'])[0]),float(np.ravel(d['u'])[0])-1j*w*H,-k2*H
    def root(x):
        a,b,c=co(x); s=np.sqrt(b*b-4*a*c+0j); r1,r2=(-b+s)/(2*a),(-b-s)/(2*a); return np.where(r1.real<r2.real,r1,r2)
    far=M if de==0 else M+25*(1+de*M)/de*.6; y=root(far)
    if de>0:
        N=1500; h=(M-far)/N; x=far
        def f(x,y): a,b,c=co(x); return -y*y-(b*y+c)/a
        for _ in range(N): k1=f(x,y); k2_=f(x+h/2,y+h/2*k1); k3=f(x+h/2,y+h/2*k2_); k4=f(x+h,y+h*k3); y=y+h/6*(k1+2*k2_+2*k3+k4); x+=h
    T={(round(p.shk2[m],6),round(n*om,9)):v for (n,m),v in zip(keys,y)}
    return lambda k2,w: T[(round(k2,6),round(w,9))]
def regrid(z,Nt,Ns,kn,deg,ng=3):
    a,b,d=[int(v) for v in z['meta'][:3]]; p0=LatPattern(str(z['kind']),a,b,z['kn'],deg=d,ng=3); p=LatPattern(str(z['kind']),Nt,Ns,kn,deg=deg,ng=ng); lo,hi=p0.br[0],p0.br[-1]
    def fun(x):
        V=p0.ev(z['C'],0,at=np.clip(x,lo,hi)); V=V+p0.ev(z['C'],1,at=np.clip(x,lo,hi))*(x-np.clip(x,lo,hi))[:,None]*np.where(x[:,None]>hi,0.,1.); W=np.zeros((len(x),p.nm))
        for k,i in p0.idx.items():
            if k in p.idx: W[:,p.idx[k]]=V[:,i]
        return W
    return p,p.fit(fun)
def mkknots(L,M,h=.5,left=.8):
    k=[-L]
    while k[-1]<M: k.append(k[-1]+(left if k[-1]<-6 else h if k[-1]<3 else 1.3*h))
    return np.array(k)
def summary(p,C,S,par):
    x=np.linspace(p.br[0],p.br[-1],400); U=p.ev(C,1,at=x); i0=p.idx[(0,0,0)]; um=U[:,i0]; var=np.sqrt(np.maximum(np.sum(U**2*p.nrm,1)-um**2,0)); j=np.where(um<0)[0]; j=j[0] if len(j) else len(x)-1
    ph=U@p.B.T; X=1+par['delta']*x; q=(2*par['delta']*X[:,None]*ph) if par['delta']>0 else 0*ph; a=np.abs(U).max(0)
    return f"cross at {x[j]:.2f} rms u' {var[j]:.2f} ratio {var[j]/max(par['mu'],1e-9):.2f}, max 2Xdu {q.max():.2f}, min r/r0 {1-q.max():.2f}, maxloc {S.Rloc.max():.1e}, tail n {max(a[i] for i,k in enumerate(p.modes) if k[0]==p.Nt):.1e} sh {max(a[i] for i,k in enumerate(p.modes) if k[1]==p.Ns):.1e}"
if __name__=="__main__":
    z=np.load(sys.argv[1]); tag=sys.argv[2]; tmax=float(sys.argv[3]); path=[tuple(map(float,s.split(','))) for s in sys.argv[4].split(';')]; Nt,Ns,L,M,h=(int(sys.argv[5]),int(sys.argv[6]),float(sys.argv[7]),float(sys.argv[8]),float(sys.argv[9])) if len(sys.argv)>5 else (int(z['meta'][0]),int(z['meta'][1]),-z['kn'][0],z['kn'][-1],None)
    p,C=regrid(z,Nt,Ns,mkknots(L,M,h) if h else z['kn'],5); t0=time.time(); print(f"modes {p.nm} splines {p.ns} unknowns {p.nm*p.ns}",flush=True); prev=None
    for q,(mu,de,nu,om) in enumerate(path):
        if time.time()-t0>tmax: print("time"); break
        par={'c':-om,'mu':mu,'delta':de,'nu':nu}; lf=lam_table(p,model_L,par)
        if lf: par['lamf']=lf; par['uinf']=-mu/((1+de*M)*(1-2*mu*de))
        else:
            U=p.ev(C,1,at=[M-1e-6]); UZ=p.ev(C,2,at=[M-1e-6]); nz=np.array([k[0]>0 for k in p.modes]); par['uinf']=-float(np.sum(2*U*UZ*p.nrm*nz))
        S=Fast(p,par,bc=make_bc(None,outer=(-.5,.5) if de==0 else None)); C1,res=S.solve(C,lam=1e-7,it=10,tmax=11); print(f"mu {mu:.3f} delta {de:.3f} eta {2*mu*de:.3f} nu {nu:.2f} om {om:.2f}: res {res:.1e}; "+summary(p,C1,S,par)+f" [{time.time()-t0:.0f}s]",flush=True); C=C1
        np.savez(f"c_{tag}.npz",C=C,kn=p.br,meta=np.array([Nt,Ns,p.deg]),kind=str(z['kind']),om=om,mu=mu,delta=de,nu=nu)
