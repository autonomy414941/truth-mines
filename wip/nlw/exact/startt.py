import sys; sys.path.insert(0,'.')
from start import *
import dfun
from meang import mean_theta
from linw import linmode
def patT(q,Nx,Ny,g,glide=False,seed=1):
    r,b,ms=dfun.run(q,Nx,Ny,glide,g,seed,nx=32,ny=32); x=np.arange(64)*2*np.pi/64; X,Y=np.meshgrid(x,x,indexing='ij'); f=lambda a,c: sum(v*a(n)*c(m) for v,(n,m) in zip(b,ms))
    gx=sum(-v*n*np.sin(n*X)*np.cos(m*Y) for v,(n,m) in zip(b,ms)); gy=sum(-v*m*q*np.cos(n*X)*np.sin(m*Y) for v,(n,m) in zip(b,ms)); Q=np.mean(gx**2+gy**2); D=Q*(r-1); u=gx/2
    return dict(q=q,b=b,ms=ms,r=r,Q=Q,D=D,rms=np.sqrt(np.mean(u**2)),sup=np.abs(u).max(),bmax=np.abs(sum(v*np.cos(n*X)*np.cos(m*Y) for v,(n,m) in zip(b,ms))).max())
def setupT(N1,N2,al,ep,pat,omt,br_xi,mu_fac=1.,amp=1.,free=('om','Kx','Ky'),Wb=.3,deg=5,w=None,glide=False,outer=.5,cut=None,tomin=None,**kw):
    c=consts(al,ep); D=pat['D']; g1=c['g1']; mu=g1**3*D/2*mu_fac; de=(c['sl']/2)*(c['epc']-ep)/mu; k1=(c['sl']/de)**.5; om=g1*omt; mut=mu/g1**2
    geo=Trav(N1,N2,glide=glide); xk=np.asarray(br_xi(de),float); sp=Spl(1+de*xk,deg=deg); par=dict(al=al,ep=ep,om=om,Kx=k1,Ky=k1*pat['q'],unit=de,**kw)
    if outer: par.update(outer=outer,oslope=g1/2)
    P=Prob(geo,sp,par,free=free,Wb=Wb); xi=(sp.X-1)/de; V=np.zeros((len(xi),geo.nm)); w=w or max(1.,mut**.5)
    s2=de*de*al/c['l']*g1; X=sp.X; Tm,qm=mean_theta(al,ep,de,kw.get('nu',0.) or 1.5*max(1.,mut)*g1,X); V[:,geo.idx[(0,0,0)]]=Tm
    if outer: par['sonic']=5.
    for (n,m),bb in zip(pat['ms'],pat['b']):
        if (n,m,0) not in geo.idx: continue
        k2=(n*n+(m*pat['q'])**2)/g1; lam=lam_of(k2,n*omt,mut); A=amp*1j*(n*omt*bb*g1/2)/lam*(1. if m==0 else .5**.5)
        if amp==0.: continue
        F=np.conj(linmode(al,ep,om,P.ksq(n,m),n,X,Tm,qm,de)); E=A*F
        V[:,geo.idx[(n,m,0)]]+=s2*E.real; V[:,geo.idx[(n,m,1)]]+=s2*E.imag
    return P,sp.fit(V),dict(de=de,Kx=k1,Ky=k1*pat['q'],mu=mu,mut=mut,g1=g1,om=om,epc=c['epc'],qs=c['qs'],D=D)
def loadT(fn,N1=None,N2=None,br=None,free=('om','Kx','Ky'),Wb=.3,par=None,deg=None):
    d=np.load(fn); kind=str(d['kind']); gl=kind.endswith('g'); n1,n2=int(d['Nt']),int(d['Ns']); g0=Trav(n1,n2,4,4,glide=gl); s0=Spl(d['br'],int(d['deg'])); g=Trav(N1 or n1,N2 or n2,glide=gl); sp=Spl(d['br'] if br is None else br,deg or int(d['deg'])); p={k[2:]:float(d[k]) for k in d.files if k.startswith('p_')}; p.update(par or {})
    A=s0.ev(d['C'],0,at=np.clip(sp.X,s0.br[0],s0.br[-1])); V=np.zeros((len(sp.X),g.nm))
    for k,i in g0.idx.items():
        if k in g.idx: V[:,g.idx[k]]=A[:,i]
    return Prob(g,sp,p,free=free,Wb=Wb),sp.fit(V)
if __name__=="__main__":
    t0=time.time()
    for (Nx,Ny) in ((3,3),(4,4)):
        for q in (.8,1.,1.3):
            for g in (.5,.7):
                p=patT(q,Nx,Ny,g); mu=p['D']/2; print(Nx,Ny,"q",q,"g",g,"ratio %.2f D %.2f mu %.2f; per unit c: rms u'/mu %.2f sup u'/mu %.2f; max|b| %.1f"%(p['r'],p['D'],mu,p['rms']/mu,p['sup']/mu,p['bmax']),"[%.0fs]"%(time.time()-t0),flush=True)
