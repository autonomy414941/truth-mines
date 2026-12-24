import sys; sys.path.insert(0,'.')
from startt import *
# tag al ep omt q Nx,Ny g N1,N2 L,M,h0,h1 tmax
tag=sys.argv[1]; al,ep,omt,q=map(float,sys.argv[2:6]); Nx,Ny=map(int,sys.argv[6].split(',')); g=float(sys.argv[7]); N1,N2=map(int,sys.argv[8].split(',')); L,M,h0,h1=map(float,sys.argv[9].split(',')); tmax=float(sys.argv[10]); t0=time.time()
pat=patT(q,Nx,Ny,g)
def br(de):
    k=[-L]
    while k[-1]<M-1e-9: x=k[-1]; k.append(x+min(h1,h0*(1+max(0,abs(x)-6)/8)))
    return k
P,C,inf=setupT(N1,N2,al,ep,pat,omt,br); print(tag,"p=%.2f"%(1+2/al),{k:round(float(v),4) for k,v in inf.items()},"modes",P.g.nm,"grid",P.g.ng,"splines",P.s.ns,"rms,sup u'/mu",round(pat['rms']*omt/(pat['D']/2),2),round(pat['sup']*omt/(pat['D']/2),2),flush=True)
print(" start res %.2e"%np.sqrt(P.cost(C)),"minH",round(P.minH,3)); P.free=()
C,r=P.solve(C,it=30,tmax=tmax*.5,every=3,lam=1e-4,stall=1e-2); print(" fixed parameters: res %.3e [%.0fs]"%(r,time.time()-t0),flush=True); report(P,C,xis=(-55,-40,-25,-15,-10,-6,-3,0,3,6,10,20,35)); save(f's0_{tag}.npz',P,C)
P.free=('om','Kx','Ky'); C,r=P.solve(C,it=60,tmax=tmax*.5,every=5,lam=1e-6,stall=5e-3); print(tag,"final res %.3e"%r,{f:round(P.par[f],5) for f in P.free}); report(P,C,xis=(-55,-40,-25,-15,-10,-6,-3,0,3,6,10,20,35)); save(f's_{tag}.npz',P,C)
