import sys; sys.path.insert(0,'.')
from start import *
tag,al,omt=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]); key=eval(sys.argv[4]); Nt,Ns=map(int,sys.argv[5].split(',')); L,M,h,hin=map(float,sys.argv[6].split(',')); mf=float(sys.argv[7]); tmax=float(sys.argv[8]); ep=float(sys.argv[9]) if len(sys.argv)>9 else 0.
pat=pats(key); t0=time.time(); P,C,inf=setup('hex',Nt,Ns,al,ep,pat,omt,mu_fac=mf,L=L,M=M,h=h,hin=hin); print(tag,"p=%.2f"%(1+2/al),{k:round(float(v),4) for k,v in inf.items()},"modes",P.g.nm,"grid",P.g.ng,"splines",P.s.ns,flush=True)
print(" start res",np.sqrt(P.cost(C)),"minH",round(P.minH,3)); C,r=P.solve(C,it=40,tmax=tmax,every=4,lam=1e-6); print(tag,"final res %.3e"%r,{f:round(P.par[f],5) for f in P.free},"beta=%.5f"%(1-P.par['ep'])); report(P,C); save(f's_{tag}.npz',P,C)
