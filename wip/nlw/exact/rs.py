# multi-start search for wave-assisted crossings, travelling lattices, exact equation. usage: rs.py tag alpha deps N1,N2 seed tmax L,M,h0,h1
import sys; sys.path.insert(0,'.')
from ramp import *
tag=sys.argv[1]; al,deps=map(float,sys.argv[2:4]); N1,N2=map(int,sys.argv[4].split(',')); seed=int(sys.argv[5]); tmax=float(sys.argv[6]); L,M,h0,h1=map(float,sys.argv[7].split(',')); rng=np.random.default_rng(seed); t0=time.time(); c=consts(al,0.); ep=c['epc']-deps; best=9.; k=0
print("alpha %.4f eps_c %.4f eps %.4f beta %.4f"%(al,c['epc'],ep,1-ep),flush=True)
while time.time()-t0<tmax:
    k+=1; q=rng.uniform(.5,1.6); g=rng.uniform(.6,1.1); omt=rng.uniform(1.5,7.); Nx,Ny=rng.integers(2,5),rng.integers(2,5); pat=patT(q,int(Nx),int(Ny),g,seed=k)
    if pat['D']<=.15: pat=dict(pat); pat['D']=.15+abs(pat['D'])
    fa=rng.uniform(1.,2.5); mf=rng.uniform(.6,1.8); amp=rng.uniform(.7,1.2)
    try:
        P,C,inf=setupT(N1,N2,al,ep,pat,omt,lambda de: brk(min(L,.93/de),M,h0,h1),mu_fac=mf,amp=amp,nu=0.); P.par['nu']=0.; P.par.update(wamp=(fa*inf['mu'],2.),fix1=5.,outer=.05); P.free=(); s0=np.sqrt(P.cost(C)); C,r=P.solve(C,it=12,lam=1e-4,verbose=False,stall=1e-2,tmax=12); P.free=('om','Kx','Ky'); C,r=P.solve(C,it=25,lam=1e-5,verbose=False,stall=5e-3,tmax=20)
    except Exception as ex: print("  fail",repr(ex)[:80],flush=True); continue
    r0=r/inf['mu']**1.5; best=min(best,r0); print(f"{k:3d} start ({Nx},{Ny}) q {q:.2f} g {g:.2f} om~ {omt:.1f} mu~ {inf['mut']:.2f} A/mu {fa:.2f} res/mu^1.5 {s0/inf['mu']**1.5:.1e} -> {r/inf['mu']**1.5:.3f} om {P.par['om']:.2f} Kx/K0 {P.par['Kx']/inf['Kx']:.2f} Ky/K0 {P.par['Ky']/inf['Kx']:.2f} {summ(P,C)} [{time.time()-t0:.0f}s]",flush=True)
    if r0<.5: save(f'rs_{tag}_{k}.npz',P,C)
