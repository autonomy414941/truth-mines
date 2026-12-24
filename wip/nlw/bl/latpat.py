import numpy as np
from solver import Pattern, LSQ, model_L
from lattice import lattice
class LatPattern(Pattern):
    """f(xi, s, w): time periodic (s = omega tau) and symmetric on a lattice (hex: D6, sq: D4); modes (n, shell, 0/1), shell 0 = constant"""
    def __init__(s,kind,Nt,Ns,knots,deg=6,ng=4,stag=False,M=None,nt=None,odd=False):
        s.kind,s.Nt,s.Ns,s.deg,s.stag=kind,Nt,Ns,deg,stag
        wt,k2,V,orbs,(I,J,ix,G)=lattice(kind,4,Ns); kmax=max(max(abs(a) for a,b in o) for o in orbs); M=M or 3*kmax+1
        wt,k2,V,orbs,(I,J,ix,G)=lattice(kind,M,Ns); s.M=M; s.shk2=np.r_[0.,k2]; s.orbs=[[(0,0)]]+orbs
        V=[]; GX=[]; GY=[]
        for o in s.orbs:
            ph=[2*np.pi*(a*I+b*J)[ix]/M for a,b in o]; kv=[a*G[0]+b*G[1] for a,b in o]; nn=len(o)**.5
            V.append(sum(np.cos(q) for q in ph)/nn); GX.append(sum(-k[0]*np.sin(q) for k,q in zip(kv,ph))/nn); GY.append(sum(-k[1]*np.sin(q) for k,q in zip(kv,ph))/nn)
        V,GX,GY=map(np.array,(V,GX,GY)); s.V=V; s.wt=wt
        par=[(o[0][0]+o[0][1])%2 for o in s.orbs]
        s.modes=[(n,m,t) for n in range(Nt+1) for m in range(Ns+1) for t in ((0,1) if n>0 else (0,)) if (not stag) or (n+par[m])%2==0]
        s.nm=len(s.modes); s.idx={k:i for i,k in enumerate(s.modes)}; nt=nt or (3*Nt+2); S=np.arange(nt)*2*np.pi/nt
        def tb(n,t,d): return (np.cos(n*S) if t==0 else np.sin(n*S)) if d==0 else (-n*np.sin(n*S) if t==0 else n*np.cos(n*S))
        s.B=np.array([np.outer(tb(n,t,0),V[m]).ravel() for n,m,t in s.modes]).T; s.Bx=np.array([np.outer(tb(n,t,1),V[m]).ravel() for n,m,t in s.modes]).T
        s.Gx=np.array([np.outer(tb(n,t,0),GX[m]).ravel() for n,m,t in s.modes]).T; s.Gy=np.array([np.outer(tb(n,t,0),GY[m]).ravel() for n,m,t in s.modes]).T
        s.k2=np.array([s.shk2[m] for n,m,t in s.modes]); s.Bl=-s.B*s.k2; W=np.outer(np.ones(nt)/nt,wt).ravel()
        s.nrm=np.array([(1. if n==0 else .5) for n,m,t in s.modes]); s.n=np.array([k[0] for k in s.modes])
        s.P=(s.B/s.nrm*W[:,None]).T; s.Pw=(s.B/np.sqrt(s.nrm)*W[:,None]).T; s.W=W
        assert np.allclose(s.P@s.B,np.eye(s.nm),atol=1e-10)
        s.set_knots(knots,ng)
def lam_of(k2,om,mu):
    a=1+1j*om
    return -k2/a if mu<1e-9 else (a-np.sqrt(a*a+8*mu*k2+0j))/(4*mu)
def make_bc(data=None,Wd=1.,Wn=1.,outer=None):
    """conditions at xi=M: gauge f_{n,0}=0, mean u=uinf, u_{n,0}=0 (if mu>0), f' = lam f for lattice modes (if mu>0 or n=0); optional data; outer=(value,weight): mean u at xi=-L"""
    def bc(p,C,par):
        d=p.deg; h=p.br[-1]-p.br[-2]; ns,nm=p.ns,p.nm; rows=[];vals=[]; l1,l2=(ns-1)*nm,(ns-2)*nm; dc=d/h; om=-par['c']; mu=par['mu']
        for (n,m,t),i in p.idx.items():
            if m==0:
                rows.append((np.array([l1+i]),np.array([1.]))); vals.append(C[-1,i]); uinf=(par.get('uinf',-mu) if n==0 else 0.)
                if n==0 or mu>1e-9: rows.append((np.array([l1+i,l2+i]),np.array([dc,-dc]))); vals.append(dc*(C[-1,i]-C[-2,i])-uinf)
                continue
            if data is not None and n>0:
                v=data.get((n,m,t),0.); rows.append((np.array([l1+i]),np.array([Wd]))); vals.append(Wd*(C[-1,i]-v))
            lam=par['lamf'](p.shk2[m],n*om) if 'lamf' in par else lam_of(p.k2[i],n*om,mu)
            if n==0 and mu<1e-9: continue
            if n==0: rows.append((np.array([l1+i,l2+i]),np.array([dc-lam.real,-dc]))); vals.append(dc*(C[-1,i]-C[-2,i])-lam.real*C[-1,i])
            elif mu>1e-9 or data is None:   # f = Re (fc + i fs) e^{-i n s}: fc'=Re lam fc - Im lam fs ; fs' = Re lam fs + Im lam fc
                j=p.idx[(n,m,1-t)]; sg=-1 if t==0 else 1
                rows.append((np.array([l1+i,l2+i,l1+j]),Wn*np.array([dc-lam.real,-dc,-sg*lam.imag]))); vals.append(Wn*(dc*(C[-1,i]-C[-2,i])-lam.real*C[-1,i]-sg*lam.imag*C[-1,j]))
        if outer is not None:
            h0=p.br[1]-p.br[0]; i=p.idx[(0,0,0)]
            from scipy.interpolate import BSpline
            if not hasattr(p,'_d2l'): p._d2l=np.array([BSpline(p.T,np.eye(p.ns)[j],p.deg).derivative(2)(p.br[0]) for j in range(3)])
            q=p._d2l*outer[1]; rows.append((np.array([0,nm,2*nm])+i,q)); vals.append(q@C[:3,i]-outer[1]*outer[0])   # mean u_xi at xi=-L
        return [(rows,np.array(vals))]
    return bc
def guess(p,b,ms,om,D,mu=0.,amp=1.):
    """b cos(n s) phi_shell (shell counted from 0 in ms -> shell+1 here)"""
    w=max(D,.3)
    def fun(z):
        z=np.asarray(z); V=np.zeros((len(z),p.nm)); zz=np.linspace(z.min()-1e-9,z.max()+1e-9,4000); uu=(w/2)*np.logaddexp(0,-zz/w)-mu*(1/(1+np.exp(-zz/w)) if mu else 0); F=np.concatenate([[0],np.cumsum((uu[1:]+uu[:-1])/2*np.diff(zz))]); F-=F[-1]
        V[:,p.idx[(0,0,0)]]=np.interp(z,zz,F)
        for (n,m),bb in zip(ms,b):
            i=p.idx[(n,m+1,0)]; j=p.idx[(n,m+1,1)]; lam=lam_of(p.k2[i],n*om,mu); A=amp*1j*(n*om*bb/2)/lam
            E=A*np.where(z>0,np.exp(lam*np.maximum(z,0)),np.exp(1j*lam.imag*z)); V[:,i]+=E.real; V[:,j]+=E.imag
        return V
    return p.fit(fun)
def wave_data(p,b,ms,om,mu=0.,amp=1.):
    M=p.br[-1]; dat={}
    for (n,m),bb in zip(ms,b):
        lam=lam_of(p.shk2[m+1],n*om,mu); A=amp*1j*(n*om*bb/2)/lam*np.exp(lam*M); dat[(n,m+1,0)]=A.real; dat[(n,m+1,1)]=A.imag
    return dat
def report(p,C,zs,show=True,S=None):
    zs=np.asarray(zs,float); zs=zs[(zs>=p.br[0])&(zs<=p.br[-1])]; U=p.ev(C,1,at=zs); UZ=p.ev(C,2,at=zs); i0=p.idx[(0,0,0)]; var=np.sqrt(np.maximum(np.sum(U**2*p.nrm,1)-U[:,i0]**2,0))
    if show:
        print("  xi      ",zs); print("  mean u  ",U[:,i0]); print("  rms u'  ",var); print("  mean u_z",UZ[:,i0])
        UU=p.ev(C,1); a=np.abs(UU); ne=max(1,len(a)//1); mx=a.max(0)
        print("  tail of u: by n",[float('%.0e'%max(mx[i] for i,k in enumerate(p.modes) if k[0]==n)) for n in range(p.Nt+1)],"by shell",[float('%.0e'%max([mx[i] for i,k in enumerate(p.modes) if k[1]==m] or [0])) for m in range(p.Ns+1)])
        if S is not None: st=max(1,len(p.xi)//12); print("  local residual",[(round(float(z),1),float('%.0e'%v)) for z,v in zip(p.xi[::st],S.Rloc[::st])])
    return U[:,i0],var
def knots(L,M,h0,h1,x1=2.):
    k=[-L]
    while k[-1]<M: k.append(k[-1]+(h0 if k[-1]<x1 else h1))
    return np.array(k)
