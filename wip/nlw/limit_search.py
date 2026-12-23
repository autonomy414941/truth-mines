# p -> oo limit of the phase equation near the cone: r_tau + (X - 1/r) r_X = Lap Psi, r = -Psi_X, radial solution r = 1/X.
# Same least squares search as full_search.py: travelling patterns, r -> 1/X at infinity, smooth up to X=0.
import numpy as np, sys, time
sys.path.insert(0,'.'); import cross; from cross import Prob, solve
np.seterr(all='ignore')
class Lim(Prob):
    def __init__(s,**k): super().__init__(1/3,**k); f=1/s.rho; s.mR0=s.mR0*f; s.mR0p=s.mR0p*f; s.rho=1.; s.gam=k.get('decay',.3)
    def envelope(s,K): a=s.gam*K*K; g=np.exp(-a*s.X); return g,-a*g,a*a*g
    def local(s,v,c,sr):
        PX,P1,P2,PXX,PX1,PX2,P11,P12,P22=v; R=-PX
        return (c*PX1-(s.XX-1/R)*PXX-(P11+sr*sr*P22))*s.w/s.al0,R
    def setup(s): super().setup(); s.al0=1.; s.w=s.w*s.al*s.rho*6
seed,tmax,nm=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=np.random.default_rng(seed); t0=time.time(); out=[]
P=Lim(nm=nm,N0=12,N1=8,NX=24,L=1.5,decay=.25); P.setup(); u=np.zeros(P.nu); u[-1]=1.; ub,f0=solve(P,u,fixed=(P.nu-1,P.nu-2)); print(f"limit equation, seed {seed}: unknowns {P.nu}, radial only {f0:.4e}",flush=True)
while time.time()-t0<tmax:
    u=np.zeros(P.nu); u[:P.N0]=ub[:P.N0]*rng.uniform(.3,1.1); o=P.N0; big=rng.choice([.3,.8,2.])
    for (n,m,ty) in P.cols: u[o:o+3]=rng.normal(size=3)*[1,.6,.3]*big/(n*n+m*m); o+=P.N1
    u[-2]=rng.uniform(.3,4); u[-1]=rng.uniform(.3,2.5); j=0
    while not P.res(u)[1] and j<14: u[P.N0:-2]*=.75; j+=1
    if not P.res(u)[1]: continue
    v,f=solve(P,u,it=50); R=-(P.vals(v)[0]).reshape(len(P.X),-1); a=(R.std(1)/R.mean(1))[P.X<4].max(); out.append((f,a,v))
lo=sorted([o for o in out if o[0]<.98*f0],key=lambda z:z[0]); print(f" starts {len(out)}, below the radial value: {len(lo)}")
for f,a,v in lo[:3]:
    z=v.copy(); z[P.N0:-2]=0; fr0=np.linalg.norm(P.res(z)[0]); zr,fr=solve(P,z,it=200,fixed=tuple(range(P.N0,P.nu))); vf,ff=solve(P,v,it=200)
    print(f"  residual {f:.5e}, wave size {a:.1e}; same mean without waves {fr0:.5e}, radial re-solved from it {fr:.5e}; pattern iterated further {ff:.5e}")
base,fb=solve(P,ub,it=400,fixed=(P.nu-1,P.nu-2)); print(f" original radial baseline iterated further: {f0:.5e} -> {fb:.5e}")
