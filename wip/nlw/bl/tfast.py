import numpy as np,time,sys
from latpat import *; from fast import Fast
z=np.load('r2_B.npz'); Nt,Ns,deg=z['meta']; p=LatPattern(str(z['kind']),Nt,Ns,z['kn'],deg=int(deg),ng=3); par={'c':-float(z['om']),'mu':float(z['mu']),'delta':0.,'nu':float(z['nu']),'uinf':-float(z['mu'])}
S=Fast(p,par,bc=make_bc(None)); C=z['C']+1e-3*np.random.default_rng(0).normal(size=z['C'].shape)
# adjoint / linearisation test
r,b,J,Jt,_=S.lin(C); v=np.random.default_rng(1).normal(size=C.size); y,y2=J(v); w1=np.random.default_rng(2).normal(size=y.size); w2=np.random.default_rng(3).normal(size=y2.size)
print("adjoint",y@w1+y2@w2,Jt(w1,w2)@v); e=1e-6; rp=S.lin(C+e*v.reshape(C.shape))[0]; rm=S.lin(C-e*v.reshape(C.shape))[0]; print("jacobian error",np.abs((rp-rm)/(2*e)-y).max(),np.abs(y).max())
t=time.time(); H=S.assemble(C)[1]; g=S.assemble(C)[2]; print("two assemblies",time.time()-t,"grad check",np.abs(g-Jt(r,b)).max(),np.abs(g).max())
t=time.time(); C,res=S.solve(C,verbose=True,tmax=15); print("res",res,"time",time.time()-t,"factorizations",S.nfac)
