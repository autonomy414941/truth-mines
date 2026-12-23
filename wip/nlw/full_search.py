# Least-squares search for travelling patterns Phi(X, W1-c tau, W2) solving the phase equation on 0<=X<oo
import numpy as np, sys, time
from numpy.polynomial import legendre as Le
class Prob:
    def __init__(s,al,nm=2,N0=10,N1=8,NX=22,L=2.0,decay=0.8):
        s.al=al; s.rho=al/2; h0=s.rho*(1-s.rho); b=2*h0/(2*h0-al*(1-2*s.rho)**2); s.L=L
        x,wq=Le.leggauss(NX); t=(x+1)/2; s.t=t; s.X=L*t/(1-t); s.wq=wq/2; X=s.X
        tX=(1-t)**2/L; tXX=-2*(1-t)**3/L**2
        def poly(N):   # Legendre polynomials in x=2t-1 with X-derivatives
            V=Le.legvander(x,N-1); V1=np.zeros_like(V); V2=np.zeros_like(V)
            for k in range(N):
                e=np.zeros(N); e[k]=1; V1[:,k]=2*Le.legval(x,Le.legder(e)) if k>0 else 0; V2[:,k]=4*Le.legval(x,Le.legder(e,2)) if k>1 else 0
            return V,V1*tX[:,None],V2*(tX**2)[:,None]+V1*tXX[:,None]
        P,P1,P2=poly(N0); e=(1-t)/L; e1=-(1-t)**2/L**2
        s.mR0=(e*s.rho); s.mR0p=(e1*s.rho)
        f=e*(1-t); f1=e1*(1-t)-e*tX
        s.mB=P*f[:,None]; s.mB1=P1*f[:,None]+P*f1[:,None]       # mean slope R and R'
        s.modes=[(n,m) for n in range(nm+1) for m in range(nm+1) if (n+m)%2==0 and (n,m)!=(0,0)]
        s.nxi=4*nm+2; s.net=2*nm+2
        xi=2*np.pi*np.arange(s.nxi)/s.nxi; eta=np.pi*(np.arange(s.net)+.5)/s.net
        s.XI,s.ET=np.meshgrid(xi,eta,indexing='ij'); s.N0=N0; s.N1=N1; Q,Q1,Q2=poly(N1)
        s.b=b; s.decay=decay; s.Q=(Q,Q1,Q2); s.cols=[]
        for (n,m) in s.modes:
            for typ in ('c','s') if n>0 else ('c',): s.cols.append((n,m,typ))
        s.nu=N0+N1*len(s.cols)+2       # + c, sratio
    def envelope(s,K):
        nu=2*K*np.sqrt(s.b)*s.decay; r=np.sqrt(s.X+s.L); g=np.exp(-nu*(r-np.sqrt(s.L)))
        return g,-nu/(2*r)*g,(nu**2/(4*r**2)+nu/(4*r**3))*g
    def lin(s,sr):   # derivative matrices of the wave part, given aspect sr
        nx=len(s.X); G=nx*s.XI.size; out=[np.zeros((G,s.nu-2)) for _ in range(9)]
        Z=np.ones(s.XI.size)
        out[0][:,:s.N0]=np.kron(-s.mB,Z[:,None]); out[3][:,:s.N0]=np.kron(-s.mB1,Z[:,None])
        Q,Q1,Q2=s.Q; o=s.N0
        for (n,m,ty) in s.cols:
            g,g1,g2=s.envelope(np.hypot(n,m*1.0))
            a0=Q*g[:,None]; a1=Q1*g[:,None]+Q*g1[:,None]; a2=Q2*g[:,None]+2*Q1*g1[:,None]+Q*g2[:,None]
            x=n*s.XI.ravel(); y=m*s.ET.ravel()
            if ty=='c': F,F1,F11=np.cos(x),-n*np.sin(x),-n*n*np.cos(x)
            else: F,F1,F11=np.sin(x),n*np.cos(x),-n*n*np.sin(x)
            C,C1,C11=np.cos(y),-m*np.sin(y),-m*m*np.cos(y); sl=slice(o,o+s.N1); o+=s.N1
            K=lambda a,z:np.kron(a,z[:,None])
            out[0][:,sl]=K(a1,F*C); out[1][:,sl]=K(a0,F1*C); out[2][:,sl]=K(a0,F*C1); out[3][:,sl]=K(a2,F*C)
            out[4][:,sl]=K(a1,F1*C); out[5][:,sl]=K(a1,F*C1); out[6][:,sl]=K(a0,F11*C); out[7][:,sl]=K(a0,F1*C1); out[8][:,sl]=K(a0,F*C11)
        return out
    def setup(s):
        s.D=s.lin(1.0); Z=np.ones(s.XI.size); s.XX=np.kron(s.X,Z); s.base=[np.zeros(len(s.XX)) for _ in range(9)]
        s.base[0]=np.kron(-s.mR0,Z); s.base[3]=np.kron(-s.mR0p,Z)
        s.w=np.kron(np.sqrt(s.wq),Z)/np.sqrt(s.XI.size)*(s.XX+s.L)/(s.al*s.rho)/6
    def local(s,v,c,sr):
        PX,P1,P2,PXX,PX1,PX2,P11,P12,P22=v; al=s.al; P2=P2*sr; PX2=PX2*sr; P12=P12*sr; P22=P22*sr*sr
        X=s.XX; R=-PX; T=1-c*P1; D=T-2*X*R; H2=R*(T-X*R)-P1*P1-P2*P2
        Qd=R*R*c*c*P11+2*R*D*c*PX1+D*D*PXX+4*R*c*(P1*P11+P2*P12)+4*D*(P1*PX1+P2*PX2)+4*(P1*P1*P11+2*P1*P2*P12+P2*P2*P22)
        E=al/H2*Qd+2*c*PX1-2*X*PXX-2*(P11+P22)+2*al*R+al*R*R*D/H2
        return E*s.w,H2
    def vals(s,u): return [s.base[i]+s.D[i]@u[:-2] for i in range(9)]
    def res(s,u):
        e,H2=s.local(s.vals(u),u[-2],u[-1]); ok=(H2.min()>0) and (s.vals(u)[0].max()<0); return e,ok
    def jac(s,u):
        v=[x.astype(complex) for x in s.vals(u)]; c,sr=u[-2],u[-1]; J=np.zeros((len(s.XX),s.nu)); h=1e-20
        for i in range(9):
            vv=list(v); vv[i]=v[i]+1j*h; J[:,:-2]+=(s.local(vv,c,sr)[0].imag/h)[:,None]*s.D[i]
        J[:,-2]=s.local(v,c+1j*h,sr)[0].imag/h; J[:,-1]=s.local(v,c,sr+1j*h)[0].imag/h
        return J
def solve(P,u,it=60,lam=1e-2,fixed=(),tol=1e-13,reg=0.0):
    e,ok=P.res(u)
    if not ok: return u,np.inf
    f=e@e; free=np.array([i for i in range(P.nu) if i not in fixed]); stall=0
    for k in range(it):
        J=P.jac(u)[:,free]; g=J.T@e; A=J.T@J; d=np.diag(A).copy()+1e-12; done=False
        for _ in range(12):
            try: st=np.linalg.solve(A+lam*np.diag(d),-g)
            except np.linalg.LinAlgError: lam*=10; continue
            u2=u.copy(); u2[free]+=st; e2,ok=P.res(u2)
            if ok and e2@e2<f: done=True; break
            lam*=5
        if not done: break
        f2=e2@e2; stall=stall+1 if f2>f*(1-1e-3) else 0; u,e,f=u2,e2,f2; lam=max(lam/6,1e-14)
        if f<tol or stall>5: break
    return u,np.sqrt(f)
def amp(P,u):
    v=P.vals(u); Z=P.XI.size; R=-v[0].reshape(-1,Z); r=R.mean(1); return np.sqrt(((R-r[:,None])**2).mean(1))/r
np.seterr(all='ignore')
if __name__=='__main__':
    al=float(sys.argv[1]); seed=int(sys.argv[2]); tmax=float(sys.argv[3]); L=float(sys.argv[4]); nm=int(sys.argv[5]); rng=np.random.default_rng(seed); t0=time.time()
    P=Prob(al,nm=nm,N0=10,N1=8,NX=22,L=L,decay=.6); P.setup(); u=np.zeros(P.nu); u[-1]=1.0; ub,f0=solve(P,u,fixed=(P.nu-1,P.nu-2))
    print(f"alpha={al:.4f} L={L:.0f} unknowns {P.nu}: radial only {f0:.4e}",flush=True); H=np.sqrt(P.rho*(1-P.rho)/L); out=[]
    while time.time()-t0<tmax:
        u=np.zeros(P.nu); u[:P.N0]=ub[:P.N0]*rng.uniform(0,1.2); o=P.N0; big=rng.choice([.3,.6,1.])
        for (n,m,ty) in P.cols:
            u[o:o+3]=rng.normal(size=3)*[1,.6,.3]*H*big/(n*n+m*m); o+=P.N1
        u[-2]=rng.uniform(.3,3.5); u[-1]=rng.uniform(.3,2.5); j=0
        while not P.res(u)[1] and j<12: u[P.N0:-2]*=.75; j+=1
        if not P.res(u)[1]: continue
        r0=np.linalg.norm(P.res(u)[0]); v,f=solve(P,u,it=45); X=P.X; e,_=P.res(v); a=amp(P,v); pk=a[(X<4*L)].max(); out.append((f,r0,pk,v))
    out.sort(key=lambda z:z[0]); w=[o for o in out if o[2]>.02]
    print(f" starts {len(out)}; ended with waves {len(w)}; below the radial value {sum(o[0]<.98*f0 for o in out)}")
    for f,r0,pk,v in (w[:5] if w else out[:2]):
        q=P.X*(-(P.vals(v)[0]).reshape(len(P.X),-1).mean(1)); print(f"  residual {f:.4e} (start {r0:.1e}) wave size {pk:.3f} c={v[-2]:.3f} s={v[-1]:.3f}  q at X/L=.1,.5,1,3,10: "+" ".join(f"{np.interp(x*L,P.X,q):.4f}" for x in (.1,.5,1,3,10)))
    np.save(f"./full_{al:.3f}_{seed}_{int(L)}.npy",np.array([o[3] for o in (w or out)[:8]]))
