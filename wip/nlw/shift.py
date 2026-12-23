# Mean flow R(X) coupled to one linear wave Re g(X) exp(i(W-Theta tau)) through its quadratic mean stress (quasi-linear model).
# Start at large X with q=X*R=al/2 and the decaying wave of size a; integrate towards the cone. How far does q move towards q_s?
import numpy as np, sys, time
np.seterr(all='ignore')
al=float(sys.argv[1]); part,parts=map(int,sys.argv[2].split('/')); tmax=float(sys.argv[3]); t0=time.time()
qs=(1-np.sqrt(1-4*al/(2+4*al)))/2; rho=al/2; sig=2*al-2
def H2(T,R,u,X): return R*(T-X*R)-u
def jm(T,R,u,X): h=H2(T,R,u,X)**al; return h*(T-2*X*R),h*R
# second order means by exact Taylor coefficients (complex step + central differences are avoided: closed forms)
def d2(X,R):
    h=R*(1-X*R); D=1-2*X*R; hT,hR=R,D; hTR=1.; hRR=-2*X; H=h**al; G=lambda a,b:al*(al-1)*a*b/h**2      # H=h^al
    Ha=dict(T=al*hT/h,R=al*hR/h,u=-al/h); Hab=dict(TT=G(hT,hT),TR=G(hT,hR)+al*hTR/h,RR=G(hR,hR)+al*hRR/h)
    j2=(Hab['TT']*D+2*Ha['T'], Hab['TR']*D+Ha['R']-2*X*Ha['T'], Hab['RR']*D-4*X*Ha['R'], Ha['u']*D)
    m2=(Hab['TT']*R, Hab['TR']*R+Ha['T'], Hab['RR']*R+2*Ha['R'], Ha['u']*R)
    return [H*x for x in j2],[H*x for x in m2]
def quad(c,g,gp,Th):   # c=(TT,TR,RR,u): mean of (1/2)(c_TT T^2+2c_TR T dR+c_RR dR^2)+c_u|v|^2, T=phi_tau, dR=-phi_X
    TT=Th**2*abs(g)**2/2; TX=(-1j*Th*g*np.conj(gp)).real/2; XX=abs(gp)**2/2
    return .5*(c[0]*TT-2*c[1]*TX+c[2]*XX)+c[3]*abs(g)**2/2
def Lc(X,R):           # L_TT, L_TX, L_XX (X means theta_X), 2H^{2al}
    h=R*(1-X*R); D=1-2*X*R; H=h**al; return al*H/h*R*R, -H-al*H/h*R*D, -2*X*H+al*H/h*D*D, 2*H
def rhs(X,y,Th):
    g,gp,R=y[0]+1j*y[1],y[2]+1j*y[3],y[4]; e=1e-6*R; ex=1e-6*X
    A=np.array(Lc(X,R)); AR=(np.array(Lc(X,R+e))-np.array(Lc(X,R-e)))/(2*e); AX=(np.array(Lc(X+ex,R))-np.array(Lc(X-ex,R)))/(2*ex)
    # (sig-iTh)(-iTh L_TT g+L_TX g')+(-iTh L_TX g+L_XX g')'+2H K^2 g=0
    f0=(sig-1j*Th)*(-1j*Th*A[0]*g+A[1]*gp)-1j*Th*(AX[1]*g+A[1]*gp)+AX[2]*gp+A[3]*g; f1=-1j*Th*AR[1]*g+AR[2]*gp
    a0,a1=-f0/A[2],-f1/A[2]                                   # g''=a0+a1 R'
    J=lambda X,R,g,gp: jm(1.,R,0.,X)[0]+quad(d2(X,R)[0],g,gp,Th); s=1e-6*(abs(g)+abs(gp)+1e-300)
    JX=(J(X+ex,R,g,gp)-J(X-ex,R,g,gp))/(2*ex); JR=(J(X,R+e,g,gp)-J(X,R-e,g,gp))/(2*e)
    dg=lambda v:(J(X,R,g+s*v,gp)-J(X,R,g-s*v,gp))/(2*s); dp=lambda v:(J(X,R,g,gp+s*v)-J(X,R,g,gp-s*v))/(2*s)
    lin=lambda z,f:z.real*f(1.)+z.imag*f(1j); M=jm(1.,R,0.,X)[1]+quad(d2(X,R)[1],g,gp,Th)
    den=JR+lin(a1,dp); Rp=(sig*M-JX-lin(gp,dg)-lin(a0,dp))/den; gpp=a0+a1*Rp
    return np.array([gp.real,gp.imag,gpp.real,gpp.imag,Rp]),den,A[2]
def run(Th,a,X0=60.,Xmin=.01):
    b=2*rho*(1-rho)/(2*rho*(1-rho)-al*(1-2*rho)**2); R=rho/X0; k=-np.sqrt(b/X0); X=X0; y=np.array([a,0,a*k,0,R])
    # let the decaying branch establish itself: integrate the pure wave first with frozen q (y[4]=rho/X) and rescale
    s=np.log(X); ds=-.004; best=(rho,X); sgn=None; tr=[]
    F=lambda s,y:(lambda r:(r[0]*np.exp(s),r[1],r[2]))(rhs(np.exp(s),y,Th))
    for k in range(4000):
        k1,den,L=F(s,y)
        if sgn is None: sgn=np.sign(den),np.sign(L)
        if np.sign(den)!=sgn[0] or np.sign(L)!=sgn[1]: return tr,'sonic',np.exp(s)
        k2=F(s+ds/2,y+ds/2*k1)[0]; k3=F(s+ds/2,y+ds/2*k2)[0]; k4=F(s+ds,y+ds*k3)[0]; y=y+ds/6*(k1+2*k2+2*k3+k4); s+=ds; X=np.exp(s); q=X*y[4]
        g=y[0]+1j*y[1]; gp=y[2]+1j*y[3]; h=y[4]*(1-q); slope=np.sqrt(abs(g)**2/2)/np.sqrt(h) if h>0 else np.nan
        tr.append((X,q,slope,np.sqrt(abs(gp)**2/2)/abs(y[4])))
        if not np.isfinite(y).all() or q<=0 or h<=0: return tr,'breakdown',X
        if slope>1.0 or tr[-1][3]>1.0: return tr,'wave too large',X
        if X<Xmin: return tr,'reached cone side',X
    return tr,'end',X
if __name__=='__main__':
    if part==0: print(f"alpha={al:.4f}: q at infinity {rho:.5f}, sonic q_s {qs:.5f}; relative wave slopes are rms |grad|/H and rms wave theta_X / mean")
    for Th in np.array([0.,.3,.6,1,1.5,2,2.5,3,4,5,7,10])[part::parts]:
        if time.time()-t0>tmax: break
        res=[]
        for a in np.logspace(-10,-2,17):
            if time.time()-t0>tmax: break
            tr,why,X=run(Th,a); T=np.array(tr); 
            if len(T)==0: continue
            ok=T[(T[:,2]<.6)&(T[:,3]<.6)]
            if len(ok)==0: continue
            res.append((ok[:,1].min(),a,why,X,ok[:,1].max()))
        if res: r=min(res); print(f"Theta={Th:5.1f}: smallest q {r[0]:.5f} (a={r[1]:.1e}, stop: {r[2]} at X={r[3]:.2f}); largest q seen {max(x[4] for x in res):.5f}",flush=True)
