# direct attack on finite deficit: planar smoothed crossing + coherent waves, ramp amplitude, then free the wave data and lower nu.
# usage: target.py tag kind mu delta omega Nt Ns L M h nu0 tmax "n,shell,b; n,shell,b; ..." "nu list"
import sys,time,numpy as np
from latpat import *; from fast import Fast; from solver import model_L
from cont import lam_table,mkknots,summary
np.set_printoptions(precision=2,suppress=True,linewidth=210)
tag,kind=sys.argv[1:3]; mu,de,om=map(float,sys.argv[3:6]); Nt,Ns=map(int,sys.argv[6:8]); L,M,h,nu0,tmax=map(float,sys.argv[8:13]); wv=[(int(a),int(b),float(c)) for a,b,c in (s.split(',') for s in sys.argv[13].split(';'))]; nus=[float(v) for v in sys.argv[14].split(',')]
t0=time.time(); p=LatPattern(kind,Nt,Ns,mkknots(L,M,h),deg=5,ng=3,stag=(kind=='sq')); par={'c':-om,'mu':mu,'delta':de,'nu':nu0}; lf=lam_table(p,model_L,par); par['lamf']=lf; eta=2*mu*de; par['uinf']=-mu/((1+de*M)*(1-eta))
print(f"{tag}: mu {mu} delta {de} eta {eta:.3f} omega {om} modes {p.nm} splines {p.ns} unknowns {p.nm*p.ns}; decay exponents",{(n,m):complex(np.round(lf(p.shk2[m],n*om),2)) for n,m,b in wv},flush=True)
def planar(z):   # smooth planar guess
    w=max(1.,nu0**.5); V=np.zeros((len(z),p.nm)); zz=np.linspace(-L-1e-6,M+1e-6,4000); X=1+de*zz; ur=-mu/(X*(1-eta)); s=1/(1+np.exp(zz/w)); uu=(w/2)*np.logaddexp(0,-zz/w)*1.+ur*(1-s); F=np.concatenate([[0],np.cumsum((uu[1:]+uu[:-1])/2*np.diff(zz))]); V[:,p.idx[(0,0,0)]]=np.interp(z,zz,F-F[-1]); return V
def waves(z,a):
    V=np.zeros((len(z),p.nm))
    for n,m,b in wv:
        lam=lf(p.shk2[m],n*om); A=a*1j*(n*om*b/2)/lam; E=A*np.where(z>0,np.exp(lam*np.maximum(z,0)),np.exp((1j*lam.imag+.15)*z)); V[:,p.idx[(n,m,0)]]+=E.real; V[:,p.idx[(n,m,1)]]+=E.imag
    return V
def data(a):
    d={}
    for n,m,b in wv: lam=lf(p.shk2[m],n*om); A=a*1j*(n*om*b/2)/lam*np.exp(lam*p.br[-1]); d[(n,m,0)]=A.real; d[(n,m,1)]=A.imag
    return d
C=p.fit(planar); C1=None; outer=(-.5,.5) if de==0 else None; Wp=p.fit(lambda z:waves(z,1.)); a0=0.
for a in (0.,.15,.3,.45,.6,.75,.9,1.):
    if time.time()-t0>tmax: break
    g=C+Wp*(a-a0) if C1 is None else C+(C-C1[0])*(a-a0)/(a0-C1[1]) if a0>C1[1] else C
    S=Fast(p,par,bc=make_bc(data(a) if a>0 else {},Wd=1.,outer=outer)); Cn,res=S.solve(g,lam=1e-8,it=10,tmax=8); C1=(C,a0) if a>0 and a0>0 else None; C,a0=Cn,a
    print(f" amp {a:.2f} nu {nu0}: res {res:.1e}; "+summary(p,C,S,par)+f" [{time.time()-t0:.0f}s]",flush=True)
for nu in nus:
    if time.time()-t0>tmax: print("time"); break
    par['nu']=nu; S=Fast(p,par,bc=make_bc(None,outer=outer)); C,res=S.solve(C,lam=1e-7,it=12,tmax=9)
    print(f" free data nu {nu}: res {res:.1e}; "+summary(p,C,S,par)+f" [{time.time()-t0:.0f}s]",flush=True)
    np.savez(f"t_{tag}.npz",C=C,kn=p.br,meta=np.array([Nt,Ns,p.deg]),kind=kind,om=om,mu=mu,delta=de,nu=nu)
report(p,C,[-9,-7,-5,-3,-2,-1,0,1,2,3,5,7],S=S)
