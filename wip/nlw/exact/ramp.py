import sys; sys.path.insert(0,'.'); WD=30.
from startt import *
def summ(P,C):
    g,sp,p=P.g,P.s,P.par; de=p['unit']; al=p['al']; i0=g.idx[(0,0,0)]; X=sp.X; A1=sp.ev(C,1); A0=sp.ev(C,0); e=1-p['ep']*A0[:,i0]; q=-X*A1[:,i0]/e; qs=consts(al,p['ep'])['qs']
    j=np.where((q[:-1]<qs)&(q[1:]>=qs))[0]; F=P.fields(C); m=F[6]; mb=m@g.W; r=(m/mb[:,None]); sel=X>1-6*de; T=F[1]; H=P.x['H'] if P.x['H'].shape==m.shape else None
    sd=np.sqrt(np.maximum(((r-1)**2)@g.W,0)); a=np.abs(sp.ev(C,1))*np.sqrt(g.nrm); a=a[sel].max(0); tot=np.sqrt((a**2).sum()-a[i0]**2)+1e-99; tn=[float(np.sqrt((a[g.n==n]**2).sum()-(a[i0]**2 if n==0 else 0))/tot) for n in range(g.Nt+1)]; ts=[float(np.sqrt((a[g.sh==n]**2).sum()-(a[i0]**2 if n==0 else 0))/tot) for n in range(g.Ns+1)]
    xs=X[j[-1]] if len(j) else np.nan; k=int(np.argmin(abs(X-xs))) if len(j) else int(np.argmin(abs(X-1)))
    return f"sonic X {xs:.3f} rms m' {sd[k]:.3f} max|..| {abs(r[k]-1).max():.2f} min m/<m> {r[sel].min():.2f}; tail n {tn[-1]:.0e} m {ts[-1]:.0e}; maxR {P.R.max():.1e}"
def ramp(P,C0,Cw,dat,nu0,amps,nus,tmax,tag,t0,it=8,free=('amp',)):
    """C0: planar guess, Cw: linear waves; P.par gets data"""
    P.par.update(data=dat,nu=nu0,amp=0.,robin=1.,Wd=WD); P.free=(); C=C0.copy(); hist=[]
    for a in amps:
        P.par['amp']=a; G=C+Cw*(a-(hist[-1][0] if hist else 0.)) if len(hist)<2 else C+(C-hist[-2][1])*(a-hist[-1][0])/(hist[-1][0]-hist[-2][0])
        C,r=P.solve(G,it=it,lam=1e-7,verbose=False,stall=3e-3,tmax=15); hist.append((a,C.copy())); print(f" amp {a:.2f} nu {nu0:.2f} res {r:.2e} {summ(P,C)} [{time.time()-t0:.0f}s]",flush=True)
        if time.time()-t0>tmax: return C
    P.free=free
    for nu in nus:
        P.par['nu']=nu; C,r=P.solve(C,it=12,lam=1e-7,verbose=False,stall=5e-3,tmax=15); print(f" nu {nu:.3f} res {r:.2e} amp {P.par['amp']:.3f} "+" ".join(f"{f}={P.par[f]:.4f}" for f in P.free if f!='amp')+f" {summ(P,C)} [{time.time()-t0:.0f}s]",flush=True)
        save(f'r_{tag}.npz',P,C)
        if time.time()-t0>tmax: break
    return C
def brk(L,M,h0,h1,x0=6.,s=8.):
    k=[-L]
    while k[-1]<M-1e-9: x=k[-1]; k.append(x+min(h1,h0*(1+max(0,abs(x)-x0)/s)))
    return np.array(k)
if __name__=="__main__":
    tag=sys.argv[1]; al,ep,omt,q=map(float,sys.argv[2:6]); Nx,Ny=map(int,sys.argv[6].split(',')); g=float(sys.argv[7]); N1,N2=map(int,sys.argv[8].split(',')); L,M,h0,h1=map(float,sys.argv[9].split(',')); tmax=float(sys.argv[10]); nuf=float(sys.argv[11]); t0=time.time(); pat=patT(q,Nx,Ny,g)
    br=lambda de: brk(min(L,.93/de),M,h0,h1); P,C,inf=setupT(N1,N2,al,ep,pat,omt,br); nu0=nuf*max(1.,inf['mut']); P,C,inf=setupT(N1,N2,al,ep,pat,omt,br,nu=nu0); P0,C0,_=setupT(N1,N2,al,ep,pat,omt,br,amp=0.,nu=nu0)
    print(tag,"p=%.2f"%(1+2/al),{k:round(float(v),4) for k,v in inf.items()},"modes",P.g.nm,"grid",P.g.ng,"splines",P.s.ns,"rms,sup u'/mu",round(pat['rms']*omt/(pat['D']/2),2),round(pat['sup']*omt/(pat['D']/2),2),flush=True)
    dat={k:float((C-C0)[-1,i]) for k,i in P.g.idx.items() if k[0]>0}
    C=ramp(P,C0,C-C0,dat,nu0,(.02,.1,.2,.3,.4,.5,.6,.7,.8,.9,1.),nu0*np.array([.7,.5,.35,.25,.17,.12,.08,.05,.03,.02,.01,0]),tmax,tag,t0); report(P,C,xis=(-55,-40,-25,-15,-10,-6,-3,0,3,6,10,20,35))
