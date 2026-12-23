# Run from this directory. Odd grids only: an even grid has a mode with zero derivative that spoils large K.
# C1: reach lam=1 on the trapped surface with triples of large K.  C2: the X-derivative of the equation there is a Riccati type
# transport equation for q=theta_XX; look for a bounded (periodic) solution by Newton from several starts.
import numpy as np, sys, time
sys.path.insert(0,'.'); from opt import Opt
np.seterr(all='ignore'); al=float(sys.argv[1]); seed=int(sys.argv[2]); tmax=float(sys.argv[3]); Kbig=float(sys.argv[4]); t0=time.time(); rng=np.random.default_rng(seed)
n=int(sys.argv[5]); P=Opt(al,n,1); N=P.N; X,Y=[g.ravel() for g in np.meshgrid(2*np.pi*np.arange(n)/n,2*np.pi*np.arange(n)/n,indexing='ij')]
def Eh(O,sg,B,p,q,dq,h):     # full phase equation at X=B+h from the Taylor data (s,p,q)
    f=[sg,p,B]; d=[[M@z for M in O] for z in f]; dd=[[[O[a]@(O[b]@z) for b in range(3)] for a in range(3)] for z in f]
    sa,pa,Ba=d; X_=B+h; tx=p+q*h; t=[sa[a]+pa[a]*h-Ba[a]*tx+(1 if a==0 else 0) for a in range(3)]
    taX=[pa[a]+dq[a]*h-Ba[a]*q for a in range(3)]
    tab=lambda a,b: dd[0][a][b]+dd[1][a][b]*h-Ba[a]*(pa[b]+dq[b]*h)-Ba[b]*(pa[a]+dq[a]*h)-dd[2][a][b]*tx+Ba[a]*Ba[b]*q
    R=-tx; D=t[0]-2*X_*R; H2=R*(t[0]-X_*R)-t[1]**2-t[2]**2
    Q=R*R*tab(0,0)-2*R*D*taX[0]+D*D*q
    for i in (1,2):
        Q=Q-4*R*t[i]*tab(0,i)+4*D*t[i]*taX[i]
        for j in (1,2): Q=Q+4*t[i]*t[j]*tab(i,j)
    return al/H2*Q-2*taX[0]-2*X_*q-2*(tab(1,1)+tab(2,2))+2*al*R+al*R*R*D/H2
def F2(O,sg,B,p,q,dq): return Eh(O,sg,B,p,q,dq,1e-20j).imag/1e-20
def riccati(O,sg,B,p,q):
    for k in range(40):
        dq=[M@q for M in O]; r=F2(O,sg,B,p,q,dq); nr=np.abs(r).max(); sc=np.abs(q).max()+1
        J=np.diag((F2(O,sg,B,p,q+sc,dq)-F2(O,sg,B,p,q-sc,dq))/(2*sc))
        for a in range(3):
            dp=list(dq); dm=list(dq); dp[a]=dq[a]+sc; dm[a]=dq[a]-sc; J=J+((F2(O,sg,B,p,q,dp)-F2(O,sg,B,p,q,dm))/(2*sc))[:,None]*O[a]
        st=np.linalg.solve(J,-r); q=q+min(1,3*sc/np.abs(st).max())*st
        if np.abs(st).max()<1e-9*sc: return q
    return None
P.tol=1e-12*Kbig**2; fixed=[(5.41,.9,2.06,np.ones(3),np.pi),(4.69,.9,2.06,np.ones(3),np.pi),(5.41,.6,2.06,np.ones(3),np.pi)]; stops=[]; cnt=dict(shapes=0,C1=0,C2=0); show=[]
while time.time()-t0<tmax-3:
    sp,an,chi=rng.uniform(1,8),rng.uniform(0,2*np.pi),rng.uniform(.5,2.6); w=rng.uniform(.5,1.3,3); ph=rng.uniform(0,2*np.pi); cnt['shapes']+=1
    if cnt['shapes']<=len(fixed): sp,an,chi,w,ph=fixed[cnt['shapes']-1]
    O=P.ops(np.array([sp*np.cos(an),sp*np.sin(an),Kbig,Kbig*np.cos(chi),Kbig*np.sin(chi)])); k3=np.hypot(1+np.cos(chi),np.sin(chi))
    sig=lambda A: A/Kbig*(w[0]*np.cos(X)+w[1]*np.cos(Y)+w[2]*np.cos(X+Y+ph)/k3)
    a,b=[P.newton(O,sig(e*.003),np.ones(N),0.) for e in (1,-1)]
    if a is None or b is None: continue
    sg=1 if a[1]>b[1] else -1; A=0.; B=np.ones(N); l=0.; dA=.004; S=None
    while dA>2e-4 and l<1 and A<.6:
        S2=P.newton(O,sig(sg*(A+dA)),B,l)
        if S2 is None or S2[3]<.05 or S2[1]>4: dA/=2; continue
        f=np.abs(np.fft.fft2(S2[0].reshape(n,n)-S2[0].mean()))
        if max(f[n//2:n//2+2].max(),f[:,n//2:n//2+2].max())>.05*f.max(): dA/=2; continue
        A+=dA; dA*=1.3; S=S2; B,l=S[0],S[1]
    stops.append((l,A))
    if l<1: continue
    lo,hi=A-dA/1.3,A
    for _ in range(30):                          # bisect to lam=1
        m=(lo+hi)/2; S2=P.newton(O,sig(sg*m),B,l)
        if S2 is None: break
        if S2[1]>1: hi=m
        else: lo=m
        S=S2
        if abs(S[1]-1)<1e-9: break
    B,l,rho=S[0],S[1],S[4]; cnt['C1']+=1; ss=sig(sg*m); z=np.zeros(N); e0=np.abs(Eh(O,ss,B,-rho,z,[z]*3,0.)).max()/al
    sol=[]
    for q0 in (0.,.1,-.1,1,-1,10,-10,Kbig*m*.1,-Kbig*m*.1):
        q=riccati(O,ss,B,-rho,np.full(N,q0))
        if q is not None and not any(np.allclose(q,x,rtol=1e-4,atol=1e-6) for x in sol): sol.append(q)
    cnt['C2']+=len(sol)>0; show.append((m,S[3],rho.std()/rho.mean(),e0,[(x.mean(),x.std()) for x in sol],sp,chi,an))
print(f"alpha={al:.4f} K={Kbig:.0f}:",cnt)
stops.sort(reverse=True); print('  largest lam reached (slope A):',[f'{a:.3f} ({b:.3f})' for a,b in stops[:8]]); show.sort(key=lambda z:z[0])
for s in show[:7]: print(f"  slope A={s[0]:.4f} min disc/mean {s[1]:.2f} rel fluct of theta_X {s[2]:.2f} |E(0)|/al {s[3]:.0e} |c|={s[5]:.2f} chi={s[6]:.2f} C2 solutions (mean,std): "+(", ".join(f"({a:.1f},{b:.1f})" for a,b in s[4][:3]) or "none"))
