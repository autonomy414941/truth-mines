# minimise R = sup u'/mu = 2*kap*sup(-b_s)/sqrt(D) over time periodic lattice patterns b(s,w), subject to Lap b_dir >= -g for every wave direction, only waves with |k|^2/n^2 <= kap^2 (propagating at the horizon when om^2=4 D kap^2)
import sys; sys.path.insert(0,'../bl')
import numpy as np,time
from scipy.optimize import minimize
from math import gcd
from lattice import lattice
def build(kind,Nt,kap2,M=None):
    R=max(8,int(np.ceil(Nt*kap2**.5*1.16))); nsh=40 if R==8 else 40*R*R//64; _,k2,_,orbs,_=lattice(kind,4,nsh,R=R); assert k2[-1]>kap2*Nt*Nt; ms=[(n,s) for n in range(1,Nt+1) for s in range(len(k2)) if k2[s]<=kap2*n*n+1e-9]; S=max(s for n,s in ms)+1; kmax=max(abs(a) for o in orbs[:S] for v in o for a in v); M=M or 3*kmax+2
    wt,k2,V,orbs,(I,J,ix,G)=lattice(kind,M,S,R=R); I=I[ix]; J=J[ix]; nt=6*Nt+2; t=np.arange(nt)*2*np.pi/nt; A={}
    for s in range(S):
        o=orbs[s]; nn=len(o)**.5; c=0;gx=0;gy=0
        for a,b in o: k=a*G[0]+b*G[1]; ph=2*np.pi*(a*I+b*J)/M; c=c+np.cos(ph)/nn; gx=gx-k[0]*np.sin(ph)/nn; gy=gy-k[1]*np.sin(ph)/nn
        A[s]=(c,gx,gy)
    f=lambda T,j: np.array([np.outer(T(n),A[s][j]).ravel() for n,s in ms]); C=f(lambda n:np.cos(n*t),0); Cs=f(lambda n:-n*np.sin(n*t),0); GX=f(lambda n:np.cos(n*t),1); GY=f(lambda n:np.cos(n*t),2); W=np.outer(np.ones(nt)/nt,wt).ravel(); L=-np.array([k2[s] for n,s in ms])
    fam={}
    for i,(n,s) in enumerate(ms):
        for a,b in orbs[s]: d=gcd(gcd(abs(a),abs(b)),n); fam.setdefault((n//d,a//d,b//d),[]).append((i,d,1/len(orbs[s])**.5))
    th=np.linspace(0,np.pi,41); rows={}
    for l in fam.values():
        key=tuple(l)
        if key not in rows:
            R=np.zeros((len(th),len(ms)))
            for i,d,a in l: R[:,i]+=L[i]*a*np.cos(d*th)
            rows[key]=R
    return ms,C,Cs,GX,GY,W,L,np.vstack(list(rows.values())),k2
def opt(kind,Nt,kap2,g=1.,seeds=3,Q=12.):
    ms,C,Cs,GX,GY,W,L,R,k2=build(kind,Nt,kap2); rng=np.random.default_rng(0); best=None
    def parts(b):
        gx=b@GX; gy=b@GY; lap=(b*L)@C; g2=gx**2+gy**2; D=W@(g2*(lap-1)); dD=(2*(GX*gx+GY*gy)*(lap-1))@W+L*((C*g2)@W); bs=-(b@Cs); mx=bs.max(); p=np.exp(Q*(bs/mx-1)*4); s=np.sum(W*p*bs)/np.sum(W*p); return D,dD,bs,p,s
    def fun(b):   # minimise t^2/D with bs<=t handled by a smooth maximum
        D,dD,bs,p,_=parts(b); z=bs*Q; m=z.max(); e=np.exp(z-m); s=(m+np.log(np.sum(W*e)))/Q; ds=-(Cs@(W*e))/np.sum(W*e)
        if D<=1e-3: return 50+10*(1e-3-D),-10*dD
        return np.log(s*s/D)*1.,2*ds/s-dD/D
    con=[dict(type='ineq',fun=lambda b:R@b+g,jac=lambda b:R)]
    def ratio(b):   # first stage: largest cubic/quadratic ratio (b = 0 is a spurious local maximum of D itself)
        gx=b@GX; gy=b@GY; lap=(b*L)@C; g2=gx**2+gy**2; N=W@(g2*lap); Qd=W@g2+1e-12; dN=(2*(GX*gx+GY*gy)*lap)@W+L*((C*g2)@W); dQ=2*((GX*gx+GY*gy)@W); return -N/Qd,-(dN/Qd-N*dQ/Qd**2)
    for _ in range(seeds):
        b0=-np.abs(rng.normal(size=len(ms)))/(-L)*g/len(ms)**.5; r=minimize(ratio,b0,jac=True,method='SLSQP',constraints=con,options=dict(maxiter=200,ftol=1e-8)); x=r.x*min(1.,g/max(1e-9,-(R@r.x).min()))
        if parts(x)[0]<=.02: continue          # no crossing possible with these waves at this g
        r=minimize(fun,x,jac=True,method='SLSQP',constraints=con,options=dict(maxiter=400,ftol=1e-9)); D,_,bs,_,_=parts(r.x)
        if D<=.02 or (R@r.x).min()<-g*1.001: r.x=x; D,_,bs,_,_=parts(x)
        val=2*kap2**.5*bs.max()/D**.5; rms=2*kap2**.5*np.sqrt(W@bs**2)/D**.5
        if best is None or val<best[0]: best=(val,rms,D,r.x,2*(D*kap2)**.5)
    return best,ms
if __name__=="__main__":
    t0=time.time()
    for kind in sys.argv[1].split(','):
        for Nt in map(int,sys.argv[2].split(',')):
            for kap2 in map(float,sys.argv[3].split(',')):
                for g in map(float,sys.argv[4].split(',')):
                    b,ms=opt(kind,Nt,kap2,g,seeds=int(sys.argv[5]) if len(sys.argv)>5 else 4)
                    if b is None: print(kind,'Nt',Nt,'kap^2',kap2,'g',g,'waves',len(ms),'-> D <= 0, no crossing',flush=True); continue
                    print(kind,"Nt",Nt,"kap^2",kap2,"g",g,"waves",len(ms),"-> sup u'/mu %.2f rms u'/mu %.2f D %.1f om %.1f"%(b[0],b[1],b[2],b[4]),"[%.0fs]"%(time.time()-t0),flush=True)
