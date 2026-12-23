# Maximise lam over travelling patterns sigma on a 2D lattice.  rho is explicit: rho=(g-cs*sqrt(g^2-4 b u))/(2b),
# g=1+sigma_tau-2 grad(sigma).grad(B), u=|grad sigma|^2, b=B-B_tau+|grad B|^2, cs=(1+2al)^(-1/2). Unknown: B and lam.
import numpy as np, sys, time
class Opt:
    def __init__(s,al,n,M):
        s.al=al; s.n=n; s.N=n*n; fr=np.fft.fftfreq(n,1/n)
        if n%2==0: fr[n//2]=0
        D=np.real(np.fft.ifft(1j*fr[:,None]*np.fft.fft(np.eye(n),axis=0),axis=0)); I=np.eye(n)
        s.P=[np.kron(D,I),np.kron(I,D)]; x=2*np.pi*np.arange(n)/n; X,Y=[g.ravel() for g in np.meshgrid(x,x,indexing='ij')]
        md=[(i,j) for i in range(0,M+1) for j in range(-M,M+1) if (i>0 or j>0) and abs(i)+abs(j)<=M+1]
        s.md=md; s.Bas=np.column_stack([np.cos(i*X+j*Y) for i,j in md]+[np.sin(i*X+j*Y) for i,j in md]); s.nd=s.Bas.shape[1]
    def ops(s,geo):      # geo=(c1,c2,k1x,k2x,k2y)
        c1,c2,a,b,d=geo; dx=a*s.P[0]+b*s.P[1]; dy=d*s.P[1]; return -(c1*dx+c2*dy),dx,dy
    def rho(s,v):        # v=[B,Bt,B1,B2,st,s1,s2]
        B,Bt,B1,B2,st,s1,s2=v; g=1+st-2*(s1*B1+s2*B2); u=s1*s1+s2*s2; b=B-Bt+B1*B1+B2*B2; De=g*g-4*b*u
        return (g-np.sqrt(De/(1+2*s.al)))/(2*b),De,b,g
    def parts(s,v,w,r,rd):   # E2 without/with the lam term; w=second derivatives [Btt,Bt1,Bt2,B11,B12,B22, stt,...]
        al=s.al; B,Bt,B1,B2,st,s1,s2=v; Btt,Bt1,Bt2,B11,B12,B22,Stt,St1,St2,S11,S12,S22=w; rt,r1,r2=rd
        T=1+st+r*Bt; V1=s1+r*B1; V2=s2+r*B2; H2=r*(T-B*r)-V1*V1-V2*V2; D=T-2*B*r; A=al/H2
        e=A*r*r*(Stt+2*Bt*rt+r*Btt)+2*(A*r*D+1)*rt
        e=e-4*A*r*(V1*(St1+Bt*r1+B1*rt+r*Bt1)+V2*(St2+Bt*r2+B2*rt+r*Bt2))-4*A*D*(V1*r1+V2*r2)
        e=e+(4*A*V1*V1-2)*(S11+2*B1*r1+r*B11)+(4*A*V2*V2-2)*(S22+2*B2*r2+r*B22)+4*A*V1*V2*2*(S12+B1*r2+B2*r1+r*B12)/1.0
        return e,2*al*r+A*r*r*D
    def fields(s,O,f): 
        dt,dx,dy=O; ft,f1,f2=dt@f,dx@f,dy@f; return [f,ft,f1,f2],[dt@ft,dt@f1,dt@f2,dx@f1,dx@f2,dy@f2]
    def F(s,O,Bv,Bw,Sv,Sw,lam):
        v=Bv+Sv[1:]; r,De,b,g=s.rho(v); rd=[M@r for M in O]; e,l=s.parts(v,Bw+Sw,r,rd); return e+lam*l,l,r,De,v,rd
    def newton(s,O,sg,B,lam,it=14,B0=1.0):
        Sv,Sw=s.fields(O,sg); N=s.N; h=1e-20; dt,dx,dy=O
        DB=[np.eye(N),dt,dx,dy]; D2=[dt@dt,dt@dx,dt@dy,dx@dx,dx@dy,dy@dy]; J=None
        for k in range(it):
            Bv,Bw=s.fields(O,B); e,l,r,De,v,rd=s.F(O,Bv,Bw,Sv,Sw,lam)
            if not np.isfinite(e).all() or De.min()<=0 or r.min()<=0: return None
            res=np.concatenate([e,[B.mean()-B0]]); nr=np.abs(res).max()
            Jr=0; Je=0
            for i in range(4):
                vv=list(v); vv[i]=v[i]+1j*h; Jr=Jr+(s.rho(vv)[0].imag/h)[:,None]*DB[i]; ee,ll=s.parts(vv,Bw+Sw,r,rd); Je=Je+((ee+lam*ll).imag/h)[:,None]*DB[i]
            w=Bw+Sw
            for i in range(6):
                ww=list(w); ww[i]=w[i]+1j*h; Je=Je+(s.parts(v,ww,r,rd)[0].imag/h)[:,None]*D2[i]
            ee,ll=s.parts(v,w,r+1j*h,rd); Je=Je+((ee+lam*ll).imag/h)[:,None]*Jr
            for i in range(3):
                rr=list(rd); rr[i]=rd[i]+1j*h; Je=Je+((s.parts(v,w,r,rr)[0]).imag/h)[:,None]*(O[i]@Jr)
            J=np.empty((N+1,N+1)); J[:N,:N]=Je; J[:N,N]=l; J[N,:N]=1/N; J[N,N]=0
            if nr<getattr(s,"tol",1e-10): return B,lam,J,De.min()/De.mean(),r
            st=np.linalg.solve(J,-res); a=min(1,.3/np.abs(st[:N]).max()); B=B+a*st[:N]; lam=lam+a*st[N]
        return None
    def grad(s,O,geo,q,B,lam,J):   # d lam / d(sigma modes, geo)
        y=np.linalg.solve(J.T,np.eye(s.N+1)[s.N])[:s.N]; sg=s.Bas@q; Bv,Bw=s.fields(O,B); g=[]; h=1e-6
        for k in range(s.nd):
            d=[s.F(O,Bv,Bw,*s.fields(O,sg+e*h*s.Bas[:,k]),lam)[0] for e in (1,-1)]; g.append(-y@(d[0]-d[1])/(2*h))
        for k in range(5):
            r=[]
            for e in (1,-1):
                G=np.array(geo,float); G[k]+=e*h; OO=s.ops(G); r.append(s.F(OO,*s.fields(OO,B),*s.fields(OO,sg),lam)[0])
            g.append(-y@(r[0]-r[1])/(2*h))
        return np.array(g)
def ascend(P,q,geo,tmax,floor=.12):
    t0=time.time(); O=P.ops(geo); S=P.newton(O,P.Bas@q,np.ones(P.N),0.0); x=np.concatenate([q,geo]); n=len(x)
    while S is None or S[3]<2*floor:
        x[:P.nd]*=.7; S=P.newton(O,P.Bas@x[:P.nd],np.ones(P.N),0.0)
        if np.abs(x[:P.nd]).max()<1e-6: return None
    Hm=np.diag(np.concatenate([np.full(P.nd,(np.abs(x[:P.nd]).max())**2),np.full(5,.05)])); mu=3e-4
    obj=lambda S:S[1]+mu*np.log(max(S[3]-floor,1e-300)) ; gp=None
    def G(x,S):
        g=P.grad(P.ops(x[P.nd:]),x[P.nd:],x[:P.nd],S[0],S[1],S[2]); return g
    f=S[1]; g=G(x,S); step=.3; his=0
    while time.time()-t0<tmax:
        d=Hm@g; dn=np.sqrt(d@g)+1e-300; ok=False; st=step
        for _ in range(7):
            x2=x+st*d/dn; O=P.ops(x2[P.nd:]); S2=P.newton(O,P.Bas@x2[:P.nd],S[0],S[1])
            if S2 is not None and S2[3]>floor and S2[1]>f and abs(np.fft.fft2(S2[0].reshape(P.n,P.n))[P.n//2-1:P.n//2+2]).max()<2e-3*P.N: ok=True; break
            st*=.35
        if not ok: break
        g2=G(x2,S2); a=x2-x; yv=-(g2-g); ys=a@yv
        if ys>1e-14: Hy=Hm@yv; Hm=Hm+np.outer(a,a)*(1+yv@Hy/ys)/ys-(np.outer(Hy,a)+np.outer(a,Hy))/ys
        gain=S2[1]-f; x,S,f,g=x2,S2,S2[1],g2; step=min(1,st*2); his=his+1 if gain<2e-4*abs(f) else 0
        if his>4: break
    return f,x,S[3]
if __name__=='__main__':
    al=float(sys.argv[1]); n=int(sys.argv[2]); M=int(sys.argv[3]); seed=int(sys.argv[4]); tmax=float(sys.argv[5]); rng=np.random.default_rng(seed)
    P=Opt(al,n,M); t0=time.time(); out=[]
    while time.time()-t0<tmax-8:
        geo=np.array([rng.uniform(1.5,4.5)*np.sqrt(1/3/al)**.5,rng.uniform(-1,1),rng.uniform(.6,2),rng.uniform(-1.5,1.5),rng.uniform(.6,2)])
        wt=np.array([(abs(i)+abs(j))**-2. for i,j in P.md]*2); q=rng.normal(size=P.nd)*wt*.08
        r=ascend(P,q,geo,min(22,tmax-(time.time()-t0)))
        if r: out.append(r)
    out.sort(key=lambda z:-z[0]); print(f"alpha={al:.4f} p={1+2/al:.0f} grid {n} modes {P.nd} runs {len(out)}; best lam:",[f"{r[0]:.4f}" for r in out[:6]],"min disc/mean",[f"{r[2]:.2f}" for r in out[:3]])
    if out: np.save(f"./opt_{al:.4f}_{M}_{seed}.npy",out[0][1]); print(" best geo c,k1x,k2:",np.round(out[0][1][-5:],3))
