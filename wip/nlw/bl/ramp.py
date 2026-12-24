# continuation: wave amplitude up, artificial smoothing nu down, limit equation (mu = delta = 0), hexagonal or square patterns
import sys,time,numpy as np
from latpat import *; import dlat
np.set_printoptions(precision=3,suppress=True,linewidth=190)
kind,om,g,Nd,Sd,Nt,Ns,M,L,tag=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),*map(int,sys.argv[4:8]),float(sys.argv[8]),float(sys.argv[9]),sys.argv[10]; stag=(kind=='sq'); tmax=float(sys.argv[11]); t0=time.time()
r,Q,_,b,ms=dlat.run(kind,Nd,Sd,g,stag,seeds=3); D=Q*(r-1); print(f"{kind} omega={om} g={g}: ratio {r:.2f} Q {Q:.2f} D {D:.2f}; waves",[(k,round(float(v),2)) for k,v in zip(ms,b)],flush=True)
p=LatPattern(kind,Nt,Ns,knots(L,M,.5,.7),stag=stag,ng=3); print(f" modes {p.nm} splines {p.ns} unknowns {p.nm*p.ns}",flush=True)
def drift(amp):   # mean u at xi=M produced by free waves
    s=0.
    for (n,m),bb in zip(ms,b):
        lam=lam_of(p.shk2[m+1],n*om,0.); s+=-.5*2*lam.real*abs(lam*amp*1j*(n*om*bb/2)/lam*np.exp(lam*M))**2
    return s
amp,nu=0.05,1.5; C=guess(p,b,ms,om,1.5,amp=amp); par={'c':-om,'mu':0.,'delta':0.,'nu':nu,'uinf':drift(amp)}
path=[(.05,1.5),(.15,1.5),(.3,1.5),(.45,1.5),(.6,1.5),(.75,1.5),(.9,1.5),(1.,1.5),(1.,1.),(1.,.7),(1.,.5),(1.,.35),(1.,.2),(1.,.1),(1.,.05),(1.,.02),(1.,.0)]
Cold=None
for k,(a1,n1) in enumerate(path):
    if time.time()-t0>tmax: print("time"); break
    C0=C.copy()
    if a1!=amp:      # scale the oscillating part
        w=np.array([1. if n==0 else a1/amp for n,m,t in p.modes]); C=C*w
    amp,nu=a1,n1; par.update(nu=nu,uinf=drift(amp)); S=LSQ(p,par,bc=make_bc(wave_data(p,b,ms,om,amp=amp))); C,res=S.solve(C,lam=1e-6,it=14,tmax=12,verbose=False)
    U,v=report(p,C,[-3,-1.5,0,1.5,3,6,M],show=False); print(f" amp {amp} nu {nu}: res {res:.2e} mean u {U} rms {v} [{time.time()-t0:.0f}s]",flush=True)
    np.savez(f"ramp_{tag}.npz",C=C,kn=p.br,meta=np.array([Nt,Ns]),om=om,mu=0.,delta=0.,nu=nu,b=b,ms=np.array(ms),amp=amp)
report(p,C,[-3,-2,-1,-.5,0,.5,1,2,3,5,8,12],S=S)
