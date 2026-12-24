import sys,time,numpy as np
from latpat import *; import dlat
np.set_printoptions(precision=3,suppress=True,linewidth=190)
kind=sys.argv[1]; om=float(sys.argv[2]); g=float(sys.argv[3]); Nd,Sd=int(sys.argv[4]),int(sys.argv[5]); Nt,Ns=int(sys.argv[6]),int(sys.argv[7]); M=float(sys.argv[8]); L=float(sys.argv[9]); tmax=float(sys.argv[10]); stag=(kind=='sq')
r,Q,_,b,ms=dlat.run(kind,Nd,Sd,g,stag,seeds=3); D=Q*(r-1); print(f"{kind} omega={om} g={g}: ratio {r:.2f} Q {Q:.2f} D {D:.2f}; waves",[(k,round(float(v),2)) for k,v in zip(ms,b)])
p=LatPattern(kind,Nt,Ns,knots(L,M,.5,.8),stag=stag); print(f" modes {p.nm} splines {p.ns} unknowns {p.nm*p.ns} phys pts {p.B.shape[0]}, shells k2 {p.shk2}")
C=guess(p,b,ms,om,D); par={'c':-om,'mu':0.,'delta':0.}
S=LSQ(p,par,bc=make_bc(wave_data(p,b,ms,om))); C,res=S.solve(C,lam=1e-3,tmax=tmax,every=10); print(f" final residual {res:.3e}"); report(p,C,[-3,-2,-1,-.5,0,.5,1,2,3,5,8,12],S=S)
np.savez(f"h0_{kind}_{om}_{g}.npz",C=C,kn=p.br,meta=np.array([Nt,Ns]),om=om,mu=0.,delta=0.)
