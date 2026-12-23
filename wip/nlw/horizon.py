# Trapped acoustic surface X=B(tau,W): unknowns sigma (given), rho=-theta_X>0, B, and the fraction lam of the
# radial (first order) term that the waves balance.  lam=0 without waves; a genuine solution needs lam=1.
# Travelling patterns: functions of W-c*tau on a periodic cell; ks = reciprocal lattice vectors.
import numpy as np
class Hor:
    def __init__(s,al,n,ks,c):
        s.al=al; s.n=n; ks=np.array(ks,float); s.dim=len(ks); d=s.dim; N=n**d; s.N=N
        fr=np.fft.fftfreq(n,1/n); fr1=fr.copy()
        if n%2==0: fr1[n//2]=0
        F=np.fft.fft(np.eye(n),axis=0); D1=np.real(np.fft.ifft(1j*fr1[:,None]*F,axis=0)); I=np.eye(n)
        P=[D1] if d==1 else [np.kron(D1,I),np.kron(I,D1)]
        s.dx=[sum(ks[a][j]*P[a] for a in range(d)) for j in range(2)]          # d/dW1, d/dW2
        c=np.array(c,float); s.dt=-(c[0]*s.dx[0]+c[1]*s.dx[1])
        x=2*np.pi*np.arange(n)/n; s.grid=[x] if d==1 else [g.ravel() for g in np.meshgrid(x,x,indexing='ij')]
        s.dd=[[s.dx[i]@s.dx[j] for j in range(2)] for i in range(2)]; s.dtx=[s.dt@s.dx[i] for i in range(2)]; s.dtt=s.dt@s.dt
    def eqs(s,sg,rho,B,lam):
        al=s.al; dt,dx=s.dt,s.dx; f=lambda M,v:M@v
        Bt=f(dt,B); Bi=[f(d,B) for d in dx]; rt=f(dt,rho); ri=[f(d,rho) for d in dx]
        T=1+f(dt,sg)+rho*Bt; V=[f(dx[i],sg)+rho*Bi[i] for i in (0,1)]
        H2=rho*(T-B*rho)-V[0]**2-V[1]**2; Dd=T-2*B*rho; M=Dd+rho*Bt-2*(V[0]*Bi[0]+V[1]*Bi[1])
        e1=al*M*M-2*H2*(B-Bt+Bi[0]**2+Bi[1]**2)
        A=al/H2; Gtt=A*rho**2; GtX=-A*rho*Dd-1; Gt=[-2*A*rho*V[i] for i in (0,1)]; GX=[2*A*Dd*V[i] for i in (0,1)]
        e2=Gtt*(f(s.dtt,sg)+2*Bt*rt+rho*f(s.dtt,B))-2*GtX*rt
        for i in (0,1):
            e2=e2+2*Gt[i]*(f(s.dtx[i],sg)+Bt*ri[i]+Bi[i]*rt+rho*f(s.dtx[i],B))-2*GX[i]*ri[i]
            for j in (0,1):
                e2=e2+(4*A*V[i]*V[j]-(2 if i==j else 0))*(f(s.dd[i][j],sg)+2*Bi[i]*ri[j]+rho*f(s.dd[i][j],B))
        e2=e2+lam*(2*al*rho+A*al/al*rho**2*Dd)
        return e1,e2,H2
    def solve(s,sg,B0=1.0,start=None,it=25):
        al=s.al; q=(1-np.sqrt(1-4*al/(2+4*al)))/2; N=s.N
        z=np.concatenate([np.full(N,q/B0),np.full(N,B0),[0.0]]) if start is None else start.copy(); h=1e-20
        def F(z):
            e1,e2,H2=s.eqs(sg,z[:N],z[N:2*N],z[2*N]); return np.concatenate([e1,e2,[z[N:2*N].mean()-B0]]),H2
        for k in range(it):
            r,H2=F(z)
            if not np.isfinite(r).all() or H2.min()<=0 or z[:N].min()<=0: return None,np.inf
            nr=np.abs(r).max()
            if nr<1e-12: break
            J=np.empty((2*N+1,2*N+1)); eps=1e-7
            for b in range(0,2*N+1): 
                zz=z.astype(complex); zz[b]+=1j*h; J[:,b]=F(zz)[0].imag/h
            st=np.linalg.solve(J,-r); a=1.0
            while a>1e-3:
                z2=z+a*st
                if z2[:N].min()>0 and F(z2)[1].min()>0 and np.abs(F(z2)[0]).max()<nr*1.5: break
                a/=2
            z=z2
        return z,nr
if __name__=='__main__':
    import sys
    al=float(sys.argv[1]); mode=sys.argv[2]; q=(1-np.sqrt(1-4*al/(2+4*al)))/2
    print(f"alpha={al:.4f} q_s={q:.5f}")
    if mode=='stripe':
        print("lam/(rel. rms of B)^2 for one wave: rows K^2 (B0=1), columns c")
        cs=[0,.5,1,2,3,5,8]; print("        "+" ".join(f"{c:9.2f}" for c in cs))
        for K2 in (.1,.3,1,3,10):
            row=[]
            for c in cs:
                H=Hor(al,12,[[np.sqrt(K2),0]],[c,0]); vals=[]
                for a in (.002,.004):
                    z,nr=H.solve(a*np.cos(H.grid[0])); 
                    vals.append(np.nan if z is None or nr>1e-9 else z[-1]/z[12:24].var())
                row.append(vals[0] if abs(vals[0]-vals[1])<.05*abs(vals[0])+1e-3 else np.nan)
            print(f"{K2:6.2f}  "+" ".join(f"{v:9.4f}" for v in row))
