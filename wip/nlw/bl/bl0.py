import numpy as np, sys, time
from solver import *
import dfun
np.set_printoptions(precision=4,suppress=True,linewidth=170)
def lam_of(k2,om,mu):
    a=1+1j*om
    return -k2/a if mu<1e-9 else (a-np.sqrt(a*a+8*mu*k2+0j))/(4*mu)
def make_bc(data,Wd=1.,Wr=1.,Wn=0.):
    """data: dict mode index -> prescribed value at xi=M (waves), None for no data"""
    def bc(p,C,par):
        d=p.deg; h=p.br[-1]-p.br[-2]; ns,nm=p.ns,p.nm; rows=[];vals=[]
        l1,l2=(ns-1)*nm,(ns-2)*nm; dc=d/h     # f'(M) = d/h (C_last - C_prev)
        for (n,m,t),i in p.idx.items():
            if n==0 and m==0:
                rows.append((np.array([l1+i]),np.array([1.]))); vals.append(C[-1,i])
                uinf=par['uinf'](par) if 'uinf' in par else -par['mu']
                rows.append((np.array([l1+i,l2+i]),np.array([dc,-dc]))); vals.append(dc*(C[-1,i]-C[-2,i])-uinf); continue
            lam=par['lamf'](n,m) if 'lamf' in par else lam_of(p.k2[i],n*par['c'],par['mu'])
            if data is not None and n>0 and (n,m,t) in data:
                rows.append((np.array([l1+i]),np.array([Wd]))); vals.append(Wd*(C[-1,i]-data[(n,m,t)]))
            if n==0:
                rows.append((np.array([l1+i,l2+i]),Wr*np.array([dc-lam.real,-dc]))); vals.append(Wr*(dc*(C[-1,i]-C[-2,i])-lam.real*C[-1,i]))
            elif Wn>0:
                j=p.idx[(n,m,1-t)]; sg=1 if t==0 else -1
                rows.append((np.array([l1+i,l2+i,l1+j]),Wr*np.array([dc-lam.real,-dc,-sg*lam.imag]))); vals.append(Wr*(dc*(C[-1,i]-C[-2,i])-lam.real*C[-1,i]-sg*lam.imag*C[-1,j]))
        return [(rows,np.array(vals))]
    return bc
def guess(p,b,ms,c,D,mu=0.,xs=0.):
    w=max(D,.3)
    def fun(z):
        z=np.asarray(z); V=np.zeros((len(z),p.nm)); s=z-xs
        # mean: u = (w/2) ln(1+exp(-s/w)); integrate numerically from the right
        zz=np.linspace(z.min()-1e-9,z.max()+1e-9,4000); uu=(w/2)*np.logaddexp(0,-(zz-xs)/w)-mu; F=np.concatenate([[0],np.cumsum((uu[1:]+uu[:-1])/2*np.diff(zz))]); F-=F[-1]
        V[:,p.idx[(0,0,0)]]=np.interp(z,zz,F)
        for (n,m),bb in zip(ms,b):
            i=p.idx[(n,m,0)]; j=p.idx[(n,m,1)]; k2=p.k2[i]; lam=lam_of(k2,n*c,mu)
            us=-c*n*bb/2; A=(-1j*us)/lam
            E=A*np.where(s>0,np.exp(lam*np.maximum(s,0)),np.exp(1j*lam.imag*s))
            V[:,i]+=E.real; V[:,j]+=-E.imag
        return V
    return p.fit(fun)
def report(p,C,par,zs):
    U=p.ev(C,1,at=zs); i0=p.idx[(0,0,0)]; nr=p.nrm
    var=np.sum(U**2*nr,1)-U[:,i0]**2; UZ=p.ev(C,2,at=zs)
    return U[:,i0],np.sqrt(np.maximum(var,0)),UZ[:,i0]
if __name__=="__main__":
    c=float(sys.argv[1]); q=float(sys.argv[2]); g=float(sys.argv[3]); N0=int(sys.argv[4]); Nx,Ny=int(sys.argv[5]),int(sys.argv[6])
    r,b,ms=dfun.run(q,N0,N0,False,g,1); L=np.array([n*n+(m*q)**2 for n,m in ms])
    x=np.arange(64)*2*np.pi/64; X,Y=np.meshgrid(x,x,indexing='ij'); gx=sum(-n*bb*np.sin(n*X)*np.cos(m*Y) for (n,m),bb in zip(ms,b)); gy=sum(-m*q*bb*np.cos(n*X)*np.sin(m*Y) for (n,m),bb in zip(ms,b)); Q=np.mean(gx**2+gy**2)
    D=Q*(r-1); print(f"c={c} q={q} g={g}: cubic/quad {r:.3f}, <|grad b|^2>={Q:.3f}, D={D:.3f}")
    print(" data",[(k,round(float(v),3)) for k,v in zip(ms,b) if abs(v)>1e-3])
    M=float(sys.argv[7]) if len(sys.argv)>7 else 3*c*c; Lm=float(sys.argv[8]) if len(sys.argv)>8 else 4.
    hmin=.5; kn=[-Lm]; 
    while kn[-1]<M: 
        s=kn[-1]; kn.append(s+(hmin if s<2 else float(__import__('os').environ.get('HM','0.8'))))
    kn=np.array(kn); p=Pattern(Nx,Ny,q,kn,deg=6,ng=4); print(f" modes {p.nm}, splines {p.ns}, unknowns {p.nm*p.ns}, M={kn[-1]:.1f}")
    C=guess(p,b,ms,c,max(D,.2)); par={'c':c,'mu':0.,'delta':0.}
    dat={k:0. for k in p.idx if k[0]>0}
    for (n,m),bb in zip(ms,b):
        lam=lam_of(n*n+(m*q)**2,n*c,0.); z=(-1j*(-c*n*bb/2))/lam*np.exp(lam*kn[-1]); dat[(n,m,0)]=z.real; dat[(n,m,1)]=-z.imag
    S=LSQ(p,par,bc=make_bc(dat)); C,r=S.solve(C,lam=1e-3,tmax=float(sys.argv[9]) if len(sys.argv)>9 else 45.,every=10); print(f" final residual {r:.3e}")
    sp=np.sqrt(np.max(p.ev(C,1)**2,0)); print(" spectrum of u by n (max over m):",[float('%.1e'%max(sp[i] for i,k in enumerate(p.modes) if k[0]==n)) for n in range(Nx+1)]," by m:",[float('%.1e'%max(sp[i] for i,k in enumerate(p.modes) if k[1]==m)) for m in range(Ny+1)])
    zs=np.array([-3,-2,-1,-.5,0,.5,1,2,3,5,8,12,20]); m_,s_,d_=report(p,C,par,zs); print(" xi   ",zs); print(" mean u",m_); print(" rms u'",s_); print(" mean u_xi",d_)
    print(" local residual (xi, value):",[(round(float(z),2),float('%.1e'%v)) for z,v in zip(p.xi[::12],S.Rloc[::12])])
    np.savez(f"bl0_c{c}_q{q}_g{g}.npz",C=C,kn=kn,b=b,ms=np.array(ms),par=np.array([c,q,g,Nx,Ny]))
