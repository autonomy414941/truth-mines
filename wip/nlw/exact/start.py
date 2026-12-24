import sys; sys.path.insert(0,'.')
from ex import *
from latpat import lam_of
import pickle
def pats(key):
    for s in 'ab':
        d=pickle.load(open(f'pats_{s}.pkl','rb'))
        if key in d: return d[key]
def knots_xi(L,M,h,hin=None,grow=1.12,xg=3.):
    """uniform spacing h on [-L,xg], geometric growth inside up to hin"""
    k=[-L]; hh=h
    while k[-1]<M-1e-9:
        if k[-1]>xg: hh=min(hh*grow,hin or 4*h)
        k.append(k[-1]+hh)
    return np.array(k)
def setup(kind,Nt,Ns,al,ep,pat,omt,mu_fac=1.,L=6.,M=30.,h=.7,hin=2.5,amp=1.,free=('om','ep'),w=None,Wb=.3,nt=None,mg=None,deg=5,shift=0.,xk=None,br=None,**kw):
    c=consts(al,ep); D=pat['D']; g1=c['g1']; mu=g1**3*D/2*mu_fac; de=(c['sl']/2)*(c['epc']-ep)/mu; K=(c['sl']/de)**.5; om=g1*omt; mut=mu/g1**2
    geo=Geo(kind,Nt,Ns,nt=nt,M=mg); xk=knots_xi(L,M,h,hin) if xk is None else xk; sp=Spl(1+de*xk if br is None else br,deg=deg); par=dict(al=al,ep=ep,om=om,K=K,unit=de,**kw)
    if br is None: par.setdefault('outer',.5); par.setdefault('oslope',g1/2); P=Prob(geo,sp,par,free=free,Wb=Wb)
    xi=(sp.X-1)/de; V=np.zeros((len(xi),geo.nm)); w=w or max(1.,mut**.5)
    zz=np.linspace(-L-.01,M+.01,6000); uu=(w/2)*np.logaddexp(0,-zz/w)-mut/(1+np.exp(-zz/w)); F=np.concatenate([[0],np.cumsum((uu[1:]+uu[:-1])/2*np.diff(zz))]); F-=np.interp(0,zz,F)
    s2=de*de*al/c['l']*g1; k0=ep*c['qs']; X=sp.X
    V[:,geo.idx[(0,0,0)]]=(-(X**k0-1)/ep if abs(ep)>1e-9 else -c['qs']*np.log(X))+s2*np.interp(xi,zz,F)
    for (n,m),bb in zip(pat['ms'],pat['b']):
        if (n,m+1,0) not in geo.idx: continue
        lam=lam_of(geo.k2s[m+1]/g1,n*omt,mut); A=amp*1j*(n*omt*bb*g1/2)/lam*np.exp(lam*shift); E=A*np.where(xi>0,np.exp(lam*np.maximum(xi,0)),np.exp((1j*lam.imag+.0)*xi))
        V[:,geo.idx[(n,m+1,0)]]+=s2*E.real; V[:,geo.idx[(n,m+1,1)]]+=s2*E.imag
    C=sp.fit(V); info=dict(de=de,K=K,mu=mu,mut=mut,g1=g1,om=om,**{k:c[k] for k in ('epc','qs')})
    return P,C,info
def report(P,C,xis=(-5,-3,-2,-1,0,1,2,4,7,12,20,30)):
    g,sp,p=P.g,P.s,P.par; de=p['unit']; al=p['al']; l=1+2*al; xi=np.array([x for x in xis if sp.br[0]<=1+de*x<=sp.br[-1]],float); X=1+de*xi; i0=g.idx[(0,0,0)]
    A1=sp.ev(C,1,at=X); A0=sp.ev(C,0,at=X); q=-X*A1[:,i0]; e=1-p['ep']*A0[:,i0]; sd=np.sqrt(np.maximum((A1**2*g.nrm).sum(1)-A1[:,i0]**2,0))*X
    print("  X        ",np.round(X,3)); print("  q/q_s    ",np.round(q/e/consts(al,p['ep'])['qs'],3)); print("  rms q'/q ",np.round(sd/abs(q),3))
    P.cost(C); F=P.F; m=F[6]; T=F[0]; H=P.x['H']; r=(m/(m@g.W)[:,None]).min(1); hh=(H/(H@g.W)[:,None]).min(1); ix=[int(np.argmin(abs(sp.X-x))) for x in X]; print("  min m/<m>",np.round(r[ix],2)); print("  min H/<H>",np.round(hh[ix],2)); print("  residual ",np.array2string(P.R[ix],formatter={'float':lambda v:'%.0e'%v}))
    u=np.abs(sp.ev(C,1))[:, :]*np.sqrt(g.nrm); sel=(sp.X>1-3*de); u=u[sel].max(0); print("  m by n:",[float('%.0e'%max(u[(g.n==n)&~((g.n==0)&(g.sh==0))])) for n in range(g.Nt+1)]," by shell:",[float('%.0e'%max([v for v,n,s in zip(u,g.n,g.sh) if s==m and not (n==0 and s==0)] or [0])) for m in range(g.Ns+1)])
def save(fn,P,C): np.savez(fn,C=C,br=P.s.br,deg=P.s.deg,kind=P.g.kind,Nt=P.g.Nt,Ns=P.g.Ns,**{'p_'+k:v for k,v in P.par.items() if np.isscalar(v)})
def load(fn,Nt=None,Ns=None,br=None,free=('om','ep'),Wb=.3,nt=None,M=None,par=None,stag=False,deg=None):
    d=np.load(fn); kind=str(d['kind']); N0,S0=int(d['Nt']),int(d['Ns']); g0=Geo(kind,N0,S0,M=8,nt=4*N0+2,stag=stag); s0=Spl(d['br'],int(d['deg'])); g=Geo(kind,Nt or N0,Ns or S0,M=M,nt=nt,stag=stag); sp=Spl(d['br'] if br is None else br,deg or int(d['deg'])); p={k[2:]:float(d[k]) for k in d.files if k.startswith('p_')}; p.update(par or {})
    A=s0.ev(d['C'],0,at=np.clip(sp.X,s0.br[0],s0.br[-1])); V=np.zeros((len(sp.X),g.nm))
    for k,i in g0.idx.items():
        if k in g.idx: V[:,g.idx[k]]=A[:,i]
    P=Prob(g,sp,p,free=free,Wb=Wb); return P,sp.fit(V)
