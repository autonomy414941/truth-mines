# Largest lam/K of three-wave patterns before the branch ends, as a function of p (K=30, odd grid), next to the flux gap 1-J(al/2)/J(q_s).
import numpy as np, sys, time
sys.path.insert(0,'.'); from opt import Opt
np.seterr(all='ignore'); n=9; Kb=30.; per=float(sys.argv[2]); X,Y=[g.ravel() for g in np.meshgrid(2*np.pi*np.arange(n)/n,2*np.pi*np.arange(n)/n,indexing='ij')]
for al in [float(a) for a in sys.argv[1].split(',')]:
    t0=time.time(); rng=np.random.default_rng(4); P=Opt(al,n,1); P.tol=1e-9; N=P.N; J=lambda q:(q*(1-q))**al*(1-2*q); qs=(1-np.sqrt(1-4*al/(2+4*al)))/2; gap=1-J(al/2)/J(qs); res=[]
    while time.time()-t0<per:
        sp,an,chi=rng.uniform(.3,4)/np.sqrt(3*al),rng.uniform(0,2*np.pi),rng.uniform(.6,2.4); w=rng.uniform(.6,1.3,3); k3=np.hypot(1+np.cos(chi),np.sin(chi))
        O=P.ops(np.array([sp*np.cos(an),sp*np.sin(an),Kb,Kb*np.cos(chi),Kb*np.sin(chi)])); r=[]
        ph=rng.uniform(0,2*np.pi); s1=(w[0]*np.cos(X)+w[1]*np.cos(Y)+w[2]*np.cos(X+Y+ph)/k3)/Kb
        a,b=[P.newton(O,e*.002*s1,np.ones(N),0.) for e in (1,-1)]
        if a is None or b is None: continue
        s1=s1 if a[1]>b[1] else -s1; A=0.;B=np.ones(N);l=0.;dA=.005;best=0.;bA=0.
        while dA>1e-3 and l<60:
            S=P.newton(O,(A+dA)*s1,B,l,it=8)
            if S is None or S[3]<.05: dA/=2; continue
            f=np.abs(np.fft.fft2(S[0].reshape(n,n)-S[0].mean()))
            if max(f[n//2:n//2+2].max(),f[:,n//2:n//2+2].max())>.05*f.max(): dA/=2; continue
            A+=dA; dA*=1.5; B,l=S[0],S[1]
            if l>best: best,bA=l,A
        res.append((best/Kb,bA,sp,chi))
    res.sort(reverse=True); v=np.array([r[0] for r in res]); print(f"p={1+2/al:6.1f} alpha={al:.4f} flux gap {gap:.2e} (9/8 al^3={9/8*al**3:.2e}) | shapes {len(v)}: best lam/K {v[0]:.4f} at slope {res[0][1]:.3f}, next {v[1]:.4f} {v[2]:.4f}, median of positive {np.median(v[v>0]) if (v>0).any() else 0:.4f}",flush=True)
