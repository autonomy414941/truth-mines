# amplitude ramp at fixed deficit mu with artificial smoothing nu, then nu -> 0. usage: kind omega g Nd Sd Nt Ns mu nu0 M tag tmax
import sys,time,numpy as np
from latpat import *; from fast import Fast; import dlat
np.set_printoptions(precision=3,suppress=True,linewidth=200)
kind,om,g=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]); Nd,Sd,Nt,Ns=map(int,sys.argv[4:8]); mu,nu0,M=map(float,sys.argv[8:11]); tag=sys.argv[11]; tmax=float(sys.argv[12]); stag=(kind=='sq'); t0=time.time(); L=float(sys.argv[13]) if len(sys.argv)>13 else 14.
r,Q,_,b,ms=dlat.run(kind,Nd,Sd,g,stag,seeds=3); D=Q*(r-1); print(f"{kind} omega={om} g={g} mu={mu}: ratio {r:.2f} Q {Q:.2f} D {D:.2f}; waves",[(k,round(float(v),2)) for k,v in zip(ms,b)],flush=True)
k=[-L]; h=.5
h=.8
while k[-1]<M: k.append(k[-1]+h); h=(.8 if k[-1]<-5 else .5 if k[-1]<2 else h*1.14)
p=LatPattern(kind,Nt,Ns,np.array(k),stag=stag,deg=5,ng=3); print(f" modes {p.nm} splines {p.ns} unknowns {p.nm*p.ns} M={k[-1]:.1f}",flush=True)
def drift(amp):
    s=0.
    for (n,m),bb in zip(ms,b):
        lam=lam_of(p.shk2[m+1],n*om,mu); s+=-.5*2*lam.real*abs(amp*(n*om*bb/2)*np.exp(lam*p.br[-1]))**2
    return s-mu
par={'c':-om,'mu':mu,'delta':0.}
osc=np.array([n>0 for n,m,t in p.modes]); hist=[]
C=guess(p,b,ms,om,max(1.5,2*mu),mu=mu,amp=.05)
path=[(a,nu0) for a in (.05,.12,.2,.3,.4,.5,.6,.7,.8,.9,1.)]+[(1.,nu0*f) for f in (.75,.5,.35,.2,.1,.05,.02,0.)]
for a,nu in path:
    if time.time()-t0>tmax: print("time"); break
    if len(hist)>=2 and hist[-1][0]!=hist[-2][0] and a!=hist[-1][0]: C=hist[-1][2]+(hist[-1][2]-hist[-2][2])*(a-hist[-1][0])/(hist[-1][0]-hist[-2][0])
    par.update(nu=nu,uinf=drift(a)); S=Fast(p,par,bc=make_bc(wave_data(p,b,ms,om,mu=mu,amp=a),outer=(-.5,.5))); C,res=S.solve(C,lam=1e-8,it=8,tmax=9); hist.append((a,nu,C.copy()))
    U,v=report(p,C,[-12,-9,-6,-3,-1.5,0,1.5,3,6,12],show=False); print(f" amp {a} nu {nu:.3f}: res {res:.1e} mean u {U} rms {v} [{time.time()-t0:.0f}s]",flush=True)
    np.savez(f"r2_{tag}.npz",C=C,kn=p.br,meta=np.array([Nt,Ns,p.deg]),kind=kind,om=om,mu=mu,delta=0.,nu=nu,b=b,ms=np.array(ms),amp=a)
report(p,C,[-13,-11,-9,-7,-5,-3,-2,-1,0,1,2,3,5,8,12],S=S)
