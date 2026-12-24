# Least-squares Newton solver for the exact one-phase equation near the cone, d=3, any alpha=2/(p-1), growth exponent beta=1-eps.
# theta = V^eps(-1/eps+Theta) (eps->0: theta=tau+Theta); e=1+Theta_tau-eps*Theta, m=-Theta_X, H=m(e-Xm)-|grad Theta|^2, y=e-2Xm
# Theta(tau,X,W) = sum over modes (n,shell,cos/sin) of splines in X.  Residual = full grid residual (not projected on the modes).
import sys,os; _d=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(_d,'..','bl')); sys.path.insert(0,_d)
import numpy as np,time,ctypes
from scipy.linalg import cholesky_banded,cho_solve_banded
from scipy.linalg.blas import dgemm,dsyrk
from scipy.interpolate import BSpline
from lattice import lattice
_k=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'kern.so')); DP=ctypes.POINTER(ctypes.c_double)
def _p(a): return a.ctypes.data_as(DP)
def mm(a,b): return dgemm(1.,a,b)
def pointwise(X,al,ep,e,et,m,mt,mX,g,gt,gm,Hs):
    """E and partial derivatives. g=(Tx,Ty), gt=grad Theta_tau, gm=grad m, Hs=(Txx,Txy,Tyy)"""
    v=g[0]**2+g[1]**2; P=g[0]*gt[0]+g[1]*gt[1]; N=g[0]*gm[0]+g[1]*gm[1]; q0=Hs[0]*g[0]+Hs[1]*g[1]; q1=Hs[1]*g[0]+Hs[2]*g[1]; Q=g[0]*q0+g[1]*q1; L=Hs[0]+Hs[2]
    y=e-2*X*m; H=m*(e-X*m)-v; A=-2*al+2*ep*(1+al); B=al*(ep-1); l=1+2*al
    c1=al*y*y-2*X*H; c2=H+al*m*y
    E=c1*mX-2*c2*mt-al*m*m*et+4*al*m*P+4*al*y*N-4*al*Q+2*H*L+A*H*m+B*y*m*m-2*al*ep*m*v
    d=dict(mX=c1,mt=-2*c2,et=-al*m*m,P=4*al*m,N=4*al*y,L=2*H)
    d['m']=-2*X*y*l*mX-2*mt*(y+al*y-2*al*X*m)-2*al*m*et+4*al*P-8*al*X*N+2*y*L+A*(H+m*y)+B*(2*m*y-2*X*m*m)-2*al*ep*v
    d['e']=(2*al*y-2*X*m)*mX-2*mt*(1+al)*m+4*al*N+2*m*L+(A+B)*m*m
    d['v']=2*X*mX+2*mt-2*L-A*m-2*al*ep*m
    return E,d,dict(v=v,P=P,N=N,Q=Q,q0=q0,q1=q1,L=L,y=y,H=H)
class Geo:
    def __init__(s,kind,Nt,Ns,M=None,nt=None,stag=False):
        s.kind,s.Nt,s.Ns=kind,Nt,Ns
        _,k2,_,orbs,_=lattice(kind,4,Ns); kmax=max(max(abs(a) for a,b in o) for o in orbs); M=M or 3*kmax+2
        wt,k2,V,orbs,(I,J,ix,G)=lattice(kind,M,Ns); s.k2s=np.r_[0.,k2]; s.orbs=[[(0,0)]]+orbs; I=I[ix]; J=J[ix]; s.wt=wt
        F=[[] for _ in range(6)]
        for o in s.orbs:
            nn=len(o)**.5; f=[0.]*6
            for a,b in o:
                k=a*G[0]+b*G[1]; ph=2*np.pi*(a*I+b*J)/M; c,sn=np.cos(ph)/nn,np.sin(ph)/nn
                for j,t in enumerate((c,-k[0]*sn,-k[1]*sn,-k[0]*k[0]*c,-k[0]*k[1]*c,-k[1]*k[1]*c)): f[j]=f[j]+t
            for j in range(6): F[j].append(f[j])
        par=[(o[0][0]+o[0][1])%2 for o in s.orbs]
        s.modes=[(n,m,t) for n in range(Nt+1) for m in range(Ns+1) for t in ((0,1) if n>0 else (0,)) if (not stag) or (n+par[m])%2==0]
        s.nm=len(s.modes); s.idx={k:i for i,k in enumerate(s.modes)}; nt=nt or 4*Nt+2; S=np.arange(nt)*2*np.pi/nt; s.nt=nt
        def tb(n,t,d):
            c,sn=np.cos(n*S),np.sin(n*S); return ((c,-n*sn,-n*n*c) if t==0 else (sn,n*c,-n*n*sn))[d]
        def mk(d,j): return np.asfortranarray(np.array([np.outer(tb(n,t,d),F[j][m]).ravel() for n,m,t in s.modes]).T)
        s.B=mk(0,0); s.Bs=mk(1,0); s.Bss=mk(2,0); s.G=[mk(0,1),mk(0,2)]; s.Gs=[mk(1,1),mk(1,2)]; s.Hs=[mk(0,3),mk(0,4),mk(0,5)]
        s.W=np.outer(np.ones(nt)/nt,wt).ravel(); s.ng=len(s.W); s.n=np.array([k[0] for k in s.modes]); s.sh=np.array([k[1] for k in s.modes]); s.k2=s.k2s[s.sh]; s.nrm=np.where(s.n==0,1.,.5)
class Trav:
    def __init__(s,N1,N2,g1=None,g2=None,glide=False):
        s.kind='trav'+('g' if glide else ''); s.Nt,s.Ns=N1,N2; s.modes=[(n,m,t) for n in range(N1+1) for m in range(N2+1) for t in ((0,1) if n>0 else (0,)) if (not glide) or (n+m)%2==0]
        s.nm=len(s.modes); s.idx={k:i for i,k in enumerate(s.modes)}; g1=g1 or 4*N1+2; g2=g2 or 2*N2+2
        S=np.arange(g1)*2*np.pi/g1; Y=(np.arange(g2)+.5)*np.pi/g2
        def tb(n,t,d): c,sn=np.cos(n*S),np.sin(n*S); return ((c,-n*sn,-n*n*c) if t==0 else (sn,n*c,-n*n*sn))[d]
        def yb(m,d): return (np.cos(m*Y),-m*np.sin(m*Y),-m*m*np.cos(m*Y))[d]*(1. if m==0 else 2**.5)
        def mk(a,b): return np.asfortranarray(np.array([np.outer(tb(n,t,a),yb(m,b)).ravel() for n,m,t in s.modes]).T)
        s.B=mk(0,0); s.Bs=mk(1,0); s.Bss=mk(2,0); s.G=[s.Bs,mk(0,1)]; s.Gs=[s.Bss,mk(1,1)]; s.Hs=[s.Bss,mk(1,1),mk(0,2)]
        s.ng=g1*g2; s.W=np.ones(s.ng)/s.ng; s.n=np.array([k[0] for k in s.modes]); s.sh=np.array([k[1] for k in s.modes]); s.nrm=np.where(s.n==0,1.,.5)
class Spl:
    def __init__(s,knots,deg=5,gq=4):
        s.br=np.asarray(knots,float); d=s.deg=deg; s.T=np.r_[[s.br[0]]*d,s.br,[s.br[-1]]*d]; s.ns=len(s.T)-d-1; g,w=np.polynomial.legendre.leggauss(gq); h=np.diff(s.br); s.gq=gq
        s.X=(s.br[:-1,None]+h[:,None]*(g+1)/2).ravel(); s.wq=(h[:,None]*w/2).ravel(); s.first=np.repeat(np.arange(len(h)),gq); s.act=s.first[:,None]+np.arange(d+1); s.N=s.basis(s.X,s.first)
    def basis(s,x,first):
        N=np.zeros((4,len(x),s.deg+1))
        for a in range(s.deg+1):
            for j in np.unique(first+a):
                e=np.zeros(s.ns); e[j]=1.; b=BSpline(s.T,e,s.deg); q=first+a==j
                for r in range(4): N[r,q,a]=(b if r==0 else b.derivative(r))(x[q])
        return N
    def ev(s,C,r=0,at=None):
        if at is None: return np.einsum('ia,iab->ib',s.N[r],C[s.act])
        b=BSpline(s.T,C,s.deg); return (b if r==0 else b.derivative(r))(np.atleast_1d(at))
    def fit(s,V,X=None):
        X=s.X if X is None else X; A=np.zeros((len(X),s.ns)); A[np.arange(len(X))[:,None],s.act]=s.N[0]; return np.linalg.lstsq(A,V,rcond=None)[0]
class Prob:
    """par: al, ep, om, K, unit (delta: residual normalised as in the near-cone model), nu; free: subset of ('om','ep','K','al')"""
    def __init__(s,geo,spl,par,free=('om','ep'),Wb=1.,bcmean='flat'): s.g,s.s,s.par,s.free,s.Wb,s.bcmean=geo,spl,dict(par),tuple(free),Wb,bcmean
    def fields(s,C,X=None,at=None):
        g,sp,p=s.g,s.s,s.par; om,ep=p['om'],p['ep']; K1,K2=s.KK(); A=[np.asfortranarray(sp.ev(C,r,at=at)) for r in range(3)]
        f=lambda a,B: dgemm(1.,A[a],B,trans_b=1)
        T=f(0,g.B); Tt=om*f(0,g.Bs); Ttt=om*om*f(0,g.Bss); G=[k*f(0,q) for k,q in zip((K1,K2),g.G)]; Gt=[om*k*f(0,q) for k,q in zip((K1,K2),g.Gs)]; Hs=[k*f(0,q) for k,q in zip((K1*K1,K1*K2,K2*K2),g.Hs)]
        m=-f(1,g.B); mt=-om*f(1,g.Bs); Gm=[-k*f(1,q) for k,q in zip((K1,K2),g.G)]; mX=-f(2,g.B)
        return T,Tt,Ttt,G,Gt,Hs,m,mt,Gm,mX
    def KK(s): p=s.par; return (p['K'],p['K']) if 'K' in p else (p['Kx'],p['Ky'])
    def ksq(s,n,m): g=s.g; K1,K2=s.KK(); return K1*K1*g.k2s[m] if hasattr(g,'k2s') else (K1*n)**2+(K2*m)**2
    def scale(s):
        al=s.par['al']; l=1+2*al; de=s.par['unit']; return l**1.5/(de*al*al)
    def resid(s,C,deriv=True):
        p=s.par; al,ep=p['al'],p['ep']; X=s.s.X[:,None]; F=s.fields(C); T,Tt,Ttt,G,Gt,Hs,m,mt,Gm,mX=F; e=1+Tt-ep*T; et=Ttt-ep*Tt
        E,d,x=pointwise(X,al,ep,e,et,m,mt,mX,G,Gt,Gm,Hs)
        if p.get('nu',0.): E=E+s.nuc()*dgemm(1.,np.asfortranarray(s.s.ev(C,3)),s.g.B,trans_b=1)
        s.minH=float((x['H']/(m*e)).min()); s.F=F; s.x=x; return E,d,x,F,e,et
    def wrow(s,C):
        """constraint: rms wave part of u=f_xi at X=1 equals par['wamp'][0], weight par['wamp'][1]"""
        sp,g,p=s.s,s.g,s.par; ns=sp.ns; d=sp.deg
        if not hasattr(sp,'jw'): j0=int(np.searchsorted(sp.br,1.)-1); sp.jw=j0; sp.Nw=np.array([BSpline(sp.T,np.eye(ns)[j0+a],d).derivative(1)(1.) for a in range(d+1)])
        cu=(1+2*p['al'])/(p['al']*p['unit']); D=sp.Nw@C[sp.jw:sp.jw+d+1]*cu; w=g.nrm*(~((g.n==0)&(g.sh==0))); A=np.sqrt(np.sum(w*D*D))+1e-300; W=p['wamp'][1]
        return (np.outer(sp.Nw*cu,w*D/A)*W).ravel(),W*(A-p['wamp'][0]),sp.jw*g.nm
    def nuc(s): p=s.par; l=1+2*p['al']; return p['nu']*p['unit']*l/p['al']/s.scale()
    def wpt(s): X=s.s.X; return np.sqrt(s.s.wq/s.par['unit'])*np.maximum(X,1.)**2*s.scale()*(s.par['wt'](X) if 'wt' in s.par else 1.)
    def bc(s,C):
        """rows (index array, coefficients, value) at the inner end"""
        g,sp,p=s.g,s.s,s.par; al,ep,om=p['al'],p['ep'],p['om']; XM=sp.br[-1]; d=sp.deg; h=sp.br[-1]-sp.br[-2]; ns,nm=sp.ns,g.nm; dc=d/h; l1,l2,l3=(ns-1)*nm,(ns-2)*nm,(ns-3)*nm; sc=s.Wb*(1+2*al)/(al*p['unit']); rows=[]
        l=1+2*al; q0=root_q(al,ep); k0=ep*q0; s.dat={}
        data=p.get('data'); cache={}
        def expo(n,m):
            key=(n,m)
            if key not in cache:
                z=np.zeros(1); E,D,_=pointwise(np.ones(1),al,ep,np.ones(1),z,q0*np.ones(1),z,(k0-1)*q0*np.ones(1),(z,z),(z,z),(z,z),(z,z,z)); nu=1j*n*om; a0=-ep*D['e']+nu*(D['e']-ep*D['et'])+nu*nu*D['et']-s.ksq(n,m)*XM*D['L']; a1=-D['m']-nu*D['mt']; a2=-D['mX']
                r=np.roots([a2[0],a1[0]-a2[0],a0[0]]); cache[key]=r[np.argmin(r.real)]
            return cache[key]
        for (n,m,t),i in g.idx.items():
            if n==0 and m==0:
                a=C[-1,i]; b=C[-2,i]; cc=C[-3,i]; h2=sp.br[-1]-sp.br[-3]
                if s.bcmean=='eq': rows.append((np.array([l1+i,l2+i]),sc*np.array([-XM*dc+q0*ep,XM*dc]),sc*(-XM*dc*(a-b)-q0*(1-ep*a))))
                elif s.bcmean=='flat':   # X d/dX of Xm = 0 (up to eps terms): Theta_X + X Theta_XX = 0
                    N2=sp.N2end if hasattr(sp,'N2end') else None
                    if N2 is None: N2=sp.N2end=np.array([BSpline(sp.T,np.eye(ns)[ns-1-j],d).derivative(2)(XM) for j in range(3)])
                    co=np.array([dc*(1-k0)+XM*N2[0],-dc*(1-k0)+XM*N2[1],XM*N2[2]])*sc*p.get('lb',p['unit']); rows.append((np.array([l1+i,l2+i,l3+i]),co,float(co@np.array([a,b,cc]))))
                rows.append((np.array([l1+i]),np.array([sc*1e-3]),sc*1e-3*(a-p.get('T0',0.)))) if abs(ep)<1e-14 and 'ep' not in s.free else None
                continue
            if data is not None and n>0:   # u-like normalisation: (Theta - amp*data)*|lam| 
                lam=expo(n,m)/XM; v=data.get((n,m,t),0.); w=sc*max(abs(lam),.05/p['unit'])*p.get('Wd',1.); rows.append((np.array([l1+i]),np.array([w]),w*(C[-1,i]-p['amp']*v))); s.dat[len(rows)-1]=-w*v
                if p.get('robin',0.)==0.: continue
            lam=expo(n,m)/XM
            if n==0: rows.append((np.array([l1+i,l2+i]),sc*np.array([dc-lam.real,-dc]),sc*(dc*(C[-1,i]-C[-2,i])-lam.real*C[-1,i])))
            else:
                j=g.idx[(n,m,1-t)]; sg=1 if t==0 else -1  # f=Re[(fc-i fs)e^{ins}]: (fc-i fs)'=lam(fc-i fs)
                rows.append((np.array([l1+i,l2+i,l1+j]),sc*np.array([dc-lam.real,-dc,-sg*lam.imag]),sc*(dc*(C[-1,i]-C[-2,i])-lam.real*C[-1,i]-sg*lam.imag*C[-1,j])))
        if p.get('outer',0.):   # mean slope of q=Xm at the outer end as in a planar crossing (excludes the flow that never crosses)
            if not hasattr(sp,'N2beg'): sp.N2beg=[np.array([BSpline(sp.T,np.eye(ns)[j],d).derivative(r)(sp.br[0]) for j in range(3)]) for r in (1,2)]
            i=g.idx[(0,0,0)]; X0=sp.br[0]; co=-(sp.N2beg[0]+X0*sp.N2beg[1])*l/al*p['outer']; ix=np.arange(3)*nm+i; rows.append((ix,co,float(co@C[:3,i])-p['outer']*p.get('oslope',.5)))
        if p.get('sonic',0.):   # gauge: the mean flow is sonic at X=1
            if not hasattr(sp,'N1s'): sp.js=[j for j in range(ns) if sp.T[j]<1.<sp.T[j+d+1]]; sp.N1s=[np.array([BSpline(sp.T,np.eye(ns)[j],d).derivative(r)(1.) if r else BSpline(sp.T,np.eye(ns)[j],d)(1.) for j in sp.js]) for r in (0,1)]
            i=g.idx[(0,0,0)]; qs=(1-l**-.5)/2; co=(-sp.N1s[1]+qs*ep*sp.N1s[0])*l/(al*p['unit'])*p['sonic']; ix=np.array(sp.js)*nm+i; rows.append((ix,co,float(co@C[sp.js,i])-p['sonic']*l/(al*p['unit'])*qs))
        if p.get('fix1',0.):    # eps != 0: theta -> c*theta is a symmetry and theta = 0 is a trivial zero of the residual, so fix the mean of Theta to 0 at X=1
            if not hasattr(sp,'N01'): sp.j1=[j for j in range(ns) if sp.T[j]<1.<sp.T[j+d+1]]; sp.N01=np.array([BSpline(sp.T,np.eye(ns)[j],d)(1.) for j in sp.j1])
            i=g.idx[(0,0,0)]; co=sp.N01*l/(al*p['unit'])*p['fix1']; rows.append((np.array(sp.j1)*nm+i,co,float(co@C[sp.j1,i])))
        return rows
    def cost(s,C):
        E=s.resid(C)[0]; s.R=np.sqrt((E**2)@s.g.W)*np.maximum(s.s.X,1.)**2*s.scale(); r=np.sum(((E**2)@s.g.W)*s.wpt()**2)
        if s.par.get('wamp'): r+=s.wrow(C)[1]**2
        return r+sum(v*v for _,_,v in s.bc(C))
    def assemble(s,C):
        g,sp,p=s.g,s.s,s.par; al,ep,om=p['al'],p['ep'],p['om']; K1,K2=s.KK(); KK=(K1,K2); E,d,x,F,e,et=s.resid(C); T,Tt,Ttt,G,Gt,Hs,m,mt,Gm,mX=F; nm,ng,nd=g.nm,g.ng,sp.deg+1; w=s.wpt(); sW=np.sqrt(g.W)
        s.R=np.sqrt((E**2)@g.W)*np.maximum(sp.X,1.)**2*s.scale()
        one=np.ones_like(E); full=lambda a: a*one if np.ndim(a)<2 or a.shape!=E.shape else a
        o0=[(-ep*d['e'],g.B),(om*(d['e']-ep*d['et']),g.Bs),(om*om*d['et'],g.Bss)]
        o0+=[(KK[c]*(2*G[c]*d['v']+Gt[c]*d['P']+Gm[c]*d['N']-8*al*x['q%d'%c]),g.G[c]) for c in (0,1)]+[(om*KK[c]*G[c]*d['P'],g.Gs[c]) for c in (0,1)]
        o0+=[(K1*K1*(-4*al*G[0]**2+d['L']),g.Hs[0]),(K1*K2*(-8*al*G[0]*G[1]),g.Hs[1]),(K2*K2*(-4*al*G[1]**2+d['L']),g.Hs[2])]
        o1=[(-d['m'],g.B),(-om*d['mt'],g.Bs)]+[(-KK[c]*d['N']*G[c],g.G[c]) for c in (0,1)]; o2=[(-d['mX'],g.B)]; nuc=s.nuc() if p.get('nu',0.) else 0.
        D=[np.zeros((ng,nm),order='F') for _ in range(3)]; ne=len(sp.br)-1; TT=np.zeros((sp.ns,nd,nm,nm)); gr=np.zeros((sp.ns,nm)); r2=0.
        cols={}
        if 'om' in s.free: cols['om']=(Tt*d['e']+(2*Ttt-ep*Tt)*d['et']+mt*d['mt']+x['P']*d['P'])/om
        if 'ep' in s.free: cols['ep']=-T*d['e']-Tt*d['et']+2*(1+al)*x['H']*m+al*x['y']*m*m-2*al*m*x['v']
        if 'K' in s.free: cols['K']=(2*x['v']*d['v']+2*x['P']*d['P']+2*x['N']*d['N']-16*al*x['Q']+2*x['L']*d['L'])/K1
        for nme,c in (('Kx',0),('Ky',1)):
            if nme in s.free: h=Hs[2*c]; cols[nme]=(2*(G[c]**2*d['v']+G[c]*Gt[c]*d['P']+G[c]*Gm[c]*d['N']+h*d['L'])-4*al*(4*G[c]**2*h+4*G[0]*G[1]*Hs[1]))/KK[c]
        if 'al' in s.free: y=x['y']; cols['al']=y*y*mX-4*m*y*mt/2-m*m*et+4*m*x['P']+4*y*x['N']-4*x['Q']+(-2+2*ep)*x['H']*m+(ep-1)*y*m*m-2*ep*m*x['v']
        nc=len(s.free); BC=np.zeros((sp.ns,nm,nc)); CC=np.zeros((nc,nc)); gc=np.zeros(nc); cs=np.stack([cols.get(k,np.zeros_like(E)) for k in s.free],-1) if nc else None
        i=0
        for k in range(ne):
            S=np.zeros((sp.gq,3,3,nm,nm)); 
            for a in range(sp.gq):
                for o,Dm in zip((o0,o1,o2),D):
                    cf=[np.ascontiguousarray(c[i]*sW*w[i]) for c,_ in o]; _k.comb(ctypes.c_long(ng),ctypes.c_long(nm),ctypes.c_long(len(o)),(DP*len(o))(*[_p(c) for c in cf]),(DP*len(o))(*[_p(b) for _,b in o]),_p(Dm))
                for r in range(3):
                    q=dsyrk(1.,D[r],trans=1,lower=0); q=np.triu(q)+np.triu(q,1).T; S[a,r,r]=q
                    for t in range(r): z=dgemm(1.,D[r],D[t],trans_a=1); S[a,r,t]=z; S[a,t,r]=z.T
                rw=E[i]*sW*w[i]; r2+=rw@rw; N=sp.N[:3,i]           # (3,nd)
                if nuc: s._o3(sp,i,a,nuc,D,S,rw,gr,k,nd,g,sW*w[i],cs[i] if nc else None,BC,TT)
                h=np.array([dm.T@rw for dm in D]); gr[k:k+nd]+=N.T@h
                if nc: tw=cs[i]*(sW*w[i])[:,None]; hh=np.array([dm.T@tw for dm in D]); BC[k:k+nd]+=np.einsum('ra,rmc->amc',N,hh); CC+=tw.T@tw; gc+=tw.T@rw
                i+=1
            NN=sp.N[:3,i-sp.gq:i]; co=np.einsum('ria,tib->abirt',NN,NN).reshape(nd*nd,-1); bl=dgemm(1.,np.asfortranarray(co),np.asfortranarray(S.reshape(sp.gq*9,-1))).reshape(nd,nd,nm,nm)
            for a in range(nd):
                for b in range(a+1): TT[k+b,a-b]+=bl[a,b]
        N_=sp.ns*nm; ab=np.zeros((nd*nm,N_),order='F'); TT=np.ascontiguousarray(TT); _k.toband(ctypes.c_long(sp.ns),ctypes.c_long(nm),ctypes.c_long(nd),_p(TT),_p(ab),ctypes.c_long(nd*nm)); gr=gr.ravel()
        BC=BC.reshape(N_,nc)
        for ir,(ix,co,v) in enumerate(s.bc(C)):
            r2+=v*v; gr[ix]+=co*v
            if 'amp' in s.free and ir in s.dat: ja=s.free.index('amp'); z=s.dat[ir]; BC[ix,ja]+=co*z; CC[ja,ja]+=z*z; gc[ja]+=z*v
            for a in range(len(ix)):
                for b in range(len(ix)):
                    if ix[a]>=ix[b]: ab[ix[a]-ix[b],ix[b]]+=co[a]*co[b]
        if p.get('wamp'):
            co,v,o=s.wrow(C); r2+=v*v; n=len(co); gr[o:o+n]+=co*v
            for j in range(n): ab[:n-j,o+j]+=co[j]*co[j:]
        return r2,ab,gr,BC.reshape(N_,nc),CC,gc
    def _o3(s,sp,i,a,nuc,D,S,rw,gr,k,nd,g,sw,csi,BC,TT):
        D3=np.asfortranarray(g.B*(nuc*sw)[:,None]); N=sp.N[:4,i]; gr[k:k+nd]+=np.outer(N[3],D3.T@rw)
        if csi is not None: BC[k:k+nd]+=np.einsum('a,mc->amc',N[3],D3.T@(csi*sw[:,None]))
        Z=[dgemm(1.,D3,D[r],trans_a=1) for r in range(3)]; Z3=dgemm(1.,D3,D3,trans_a=1)
        for x in range(nd):
            for y in range(x+1):
                b=N[3,x]*N[3,y]*Z3
                for r in range(3): b=b+N[3,x]*N[r,y]*Z[r]+N[r,x]*N[3,y]*Z[r].T
                TT[k+y,x-y]+=b
    def solve(s,C,it=30,lam=1e-6,tmax=60.,verbose=True,tol=1e-9,every=1,stall=2e-3,maxstep=None,dampc=0.):
        t0=time.time(); hist=[]; r2,ab,g,BC,CC,gc=s.assemble(C); nc=len(s.free); s.log=[]
        for k in range(it):
            ok=False; dg=ab[0]+1e-9*ab[0].max()
            for tr in range(9):
                H=ab.copy(order='F'); H[0]+=lam*dg
                try: L=cholesky_banded(H,lower=True,overwrite_ab=True,check_finite=False)
                except np.linalg.LinAlgError: lam=max(lam*10,1e-13); continue
                Z=cho_solve_banded((L,True),np.column_stack([-g]+([BC] if nc else [])),check_finite=False); dx=Z[:,0]; dc=np.zeros(nc)
                if nc: Y=Z[:,1:]; M=CC*(1+0*lam)+np.diag(lam*np.diag(CC)+dampc*np.diag(CC))-BC.T@Y; dc=np.linalg.solve(M,-(gc+BC.T@dx)); dx=dx-Y@dc
                old=[s.par[f] for f in s.free]
                for f,o,v in zip(s.free,old,dc): s.par[f]=o+v
                q2=s.cost(C+dx.reshape(C.shape)) if all(s.par[f]>0 for f in s.free if f!='ep') else np.inf
                if np.isfinite(q2) and q2<r2 and s.minH>-np.inf: ok=True; break
                for f,o in zip(s.free,old): s.par[f]=o
                lam=max(lam*10,1e-12)
            if not ok: break
            C=C+dx.reshape(C.shape); hist.append(r2); red=1-q2/r2; lam=max(lam/(10 if tr==0 else 2),1e-14)
            if verbose and k%every==0: print(f"   it {k} res {np.sqrt(r2):.3e} -> {np.sqrt(q2):.3e} lam {lam:.0e} "+" ".join(f"{f}={s.par[f]:.5f}" for f in s.free)+f" minH {s.minH:.3f} [{time.time()-t0:.0f}s]",flush=True)
            if q2<tol**2 or red<stall or time.time()-t0>tmax: r2=q2; break
            r2,ab,g,BC,CC,gc=s.assemble(C)
        return C,np.sqrt(s.cost(C))
def root_q(al,ep):
    """planar equilibrium: 2q+2 eps l q(1-q)=al"""
    l=1+2*al
    if abs(ep)<1e-13: return al/2
    a=-2*ep*l; b=2+2*ep*l; c=-al; r=np.roots([a,b,c]).real; return float(r[np.argmin(abs(r-al/2))])
def consts(al,ep):
    l=1+2*al; sl=l**.5; qs=(1-1/sl)/2; k0=ep*qs; z=np.zeros(1); o=np.ones(1)
    E,D,_=pointwise(o,al,ep,o,z,qs*o,z,(k0-1)*qs*o,(z,z),(z,z),(z,z),(z,z,z)); return dict(l=l,sl=sl,qs=qs,epc=1-2/(l+sl),g1=float(sl*D['m'][0]/al),k0=k0)
