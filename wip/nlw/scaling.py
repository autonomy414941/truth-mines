import numpy as np, sys, time
sys.path.insert(0,'.'); from opt import Opt
np.seterr(all='ignore'); al=float(sys.argv[1]); seed=int(sys.argv[2]); tmax=float(sys.argv[3]); t0=time.time(); rng=np.random.default_rng(seed)
n=11; P=Opt(al,n,1); X,Y=[g.ravel() for g in np.meshgrid(2*np.pi*np.arange(n)/n,2*np.pi*np.arange(n)/n,indexing='ij')]
def sig(K,A,w,ph,chi): k3=np.hypot(1+np.cos(chi),np.sin(chi)); return A/K*(w[0]*np.cos(X)+w[1]*np.cos(Y)+w[2]*np.cos(X+Y+ph)/k3)
def geo(K,c,chi): return np.array([c[0],c[1],K,K*np.cos(chi),K*np.sin(chi)])
def lam(K,A,sh):
    sp,an,chi,w,ph=sh; S=P.newton(P.ops(geo(K,(sp*np.cos(an),sp*np.sin(an)),chi)),sig(K,A,w,ph,chi),np.ones(P.N),0.0); return np.nan if S is None else S[1]
Ks=(5.,10.,20.,40.,80.); print(f"alpha={al:.4f}: small-slope expansion lam = e2*A^2 + e3*A^3, per K; two slopes A as a consistency check")
shapes=[]; fit=[]
while time.time()-t0<tmax-4:
    sh=(rng.uniform(1,8),rng.uniform(0,2*np.pi),rng.uniform(.5,2.6),rng.uniform(.5,1.3,3),rng.uniform(0,2*np.pi)); e2=[];e3=[];chk=[]
    for K in Ks:
        v=[]
        for A in (.004,.008):
            a,b=lam(K,A,sh),lam(K,-A,sh); v.append(((a+b)/2/A**2,(a-b)/2/A**3))
        e2.append(v[0][0]); e3.append(v[0][1]); chk.append(abs(v[1][1]/v[0][1]-1))
    e2,e3,chk=map(np.array,(e2,e3,chk))
    if not np.isfinite(e2+e3).all(): continue
    s=np.polyfit(np.log(Ks[1:]),np.log(np.abs(e3[1:])),1)[0]; fit.append((s,e2[-1]/e2[0],chk.max()))
    if len(fit)<=5: print(f" |c|={sh[0]:.2f} chi={sh[2]:.2f}  e2: "+" ".join(f"{x:10.3f}" for x in e2)+"   e3: "+" ".join(f"{x:11.2f}" for x in e3)+f"   slope of ln|e3| {s:.2f}  A-check {chk.max():.0e}",flush=True)
f=np.array(fit); good=f[f[:,2]<.2]
print(f" shapes {len(f)}, consistent in A {len(good)}: exponent of K in e3: median {np.median(good[:,0]):.3f}, quartiles {np.percentile(good[:,0],25):.3f} {np.percentile(good[:,0],75):.3f}; e2(K=80)/e2(K=5) median {np.median(good[:,1]):.3f}")
# why does the continuation stop?  one shape, sign chosen for lam>0
sh=(5.46,4.35,2.51,np.ones(3),0.); 
for ph in (0.,np.pi/2,np.pi,3*np.pi/2):
    s2=sh[:4]+(ph,); print(f" phase {ph:.2f} K=80: "+" ".join(f"A={A:.3f}:{lam(80.,A,s2):.5f}" for A in (.01,.02,.04,.08)))
