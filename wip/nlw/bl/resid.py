import numpy as np,sys
from latpat import *; from fast import Fast
np.set_printoptions(precision=3,suppress=True,linewidth=200)
z=np.load(sys.argv[1]); Nt,Ns,deg=z['meta']; p=LatPattern(str(z['kind']),Nt,Ns,z['kn'],deg=int(deg),ng=3); par={'c':-float(z['om']),'mu':float(z['mu']),'delta':float(z['delta']),'nu':float(z['nu']),'uinf':-float(z['mu'])}
S=Fast(p,par,bc=make_bc(None)); C=z['C']; R,_,v=S._state(C); R=R/S.w
print("which modes carry the residual (n,shell,phase):",sorted([(float('%.1e'%x),k) for x,k in zip(np.sqrt((R**2).max(0)),p.modes)],reverse=True)[:8]); st=max(1,len(p.xi)//22)
print("local residual by xi",[(round(float(a),1),float('%.0e'%b)) for a,b in zip(p.xi[::st],np.sqrt((R**2).sum(1))[::st])])
U=p.ev(C,1); a=np.abs(U).max(0); print("u by n",[float('%.1e'%max(a[i] for i,k in enumerate(p.modes) if k[0]==n)) for n in range(Nt+1)],"by shell",[float('%.1e'%max(a[i] for i,k in enumerate(p.modes) if k[1]==m)) for m in range(Ns+1)])
