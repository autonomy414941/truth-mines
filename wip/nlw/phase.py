# For each triple shape scan the relative phase; reach lam=1 (C1) and look for a bounded q=theta_XX (C2).
import numpy as np, sys, time
sys.path.insert(0,'.'); src=open('cond2_b.py').read()
al,seed,tmax,Kb,n=sys.argv[1:6]; sys.argv=['x',al,seed,tmax,Kb,n]; exec(src[:src.index("P.tol=")].rsplit("\n",1)[0]); P.tol=1e-12*Kbig**2
def reach(O,w,ph,chi):
    k3=np.hypot(1+np.cos(chi),np.sin(chi)); s1=(w[0]*np.cos(X)+w[1]*np.cos(Y)+w[2]*np.cos(X+Y+ph)/k3)/Kbig; A=0.;l=0.;B=np.ones(N);dA=.008;prev=None
    while dA>1.5e-3 and A<.3:
        S=P.newton(O,(A+dA)*s1,B,l,it=8)
        if S is None or S[3]<.05: dA/=2; continue
        f=np.abs(np.fft.fft2(S[0].reshape(n,n)-S[0].mean()))
        if max(f[n//2:n//2+2].max(),f[:,n//2:n//2+2].max())>.05*f.max(): dA/=2; continue
        if S[1]>=1:                         # secant to lam=1
            a0,l0,a1,l1=A,l,A+dA,S[1]
            for _ in range(12):
                a=a0+(1-l0)*(a1-a0)/(l1-l0); T=P.newton(O,a*s1,B,l,it=10)
                if T is None: return None
                if abs(T[1]-1)<1e-8: return a,T,a*s1
                if T[1]>1: a1,l1=a,T[1]
                else: a0,l0=a,T[1]
            return None
        if S[1]<-.3: return None
        A+=dA; dA*=1.5; B,l=S[0],S[1]
    return None
n=int(n); tot=dict(shapes=0,tried=0,C1=0,C2=0,both_with_q_below=0); hits=[]
while time.time()-t0<tmax-2:
    sp,an,chi=rng.uniform(2,9),rng.uniform(0,2*np.pi),rng.uniform(.6,2.4); w=rng.uniform(.6,1.3,3); tot['shapes']+=1; line=''
    O=P.ops(np.array([sp*np.cos(an),sp*np.sin(an),Kbig,Kbig*np.cos(chi),Kbig*np.sin(chi)]))
    for ph in 2*np.pi*np.arange(8)/8:
        if time.time()-t0>tmax-2: break
        tot['tried']+=1; R=reach(O,w,ph,chi)
        if R is None: line+='.'; continue
        a,T,sg=R; B,rho=T[0],T[4]; z=np.zeros(N)
        if np.abs(Eh(O,sg,B,-rho,z,[z]*3,0.)).max()/al>1e-4: line+='?'; continue
        tot['C1']+=1; sol=[]
        for q0 in (0.,.15,1.,-1.,-np.sqrt(Kbig)*.1,np.sqrt(Kbig)*.1,np.sqrt(Kbig),-np.sqrt(Kbig)):
            q=riccati(O,sg,B,-rho,np.full(N,q0))
            if q is not None and not any(np.allclose(q,x,rtol=1e-3,atol=1e-5) for x in sol): sol.append(q)
        line+='2' if sol else '1'
        if sol: tot['C2']+=1; hits.append((sp,an,chi,ph,a,T[3],rho.std()/rho.mean(),[(x.mean(),x.std()) for x in sol],w))
    if len(line)>0 and ('1' in line or '2' in line) and tot['shapes']<40: print(f" |c|={sp:.2f} chi={chi:.2f} phases: {line}")
print(f"alpha={al:.4f} K={Kbig:.0f} grid {n}:",{k:v for k,v in tot.items() if k!='both_with_q_below'}, " ( . lam=1 not reached, 1 C1 only, 2 C1 and C2 )")
for h in hits[:6]: print(f"  C1+C2: |c|={h[0]:.3f} angle={h[1]:.3f} chi={h[2]:.3f} phase={h[3]:.2f} slope={h[4]:.4f} disc {h[5]:.2f} fluct {h[6]:.2f} q (mean,std): "+", ".join(f"({a:.2f},{b:.2f})" for a,b in h[7][:3]))
np.save(f"./hits_{al:.3f}_{seed}_{int(Kbig)}.npy",np.array([list(h[:5])+list(h[8]) for h in hits]))
