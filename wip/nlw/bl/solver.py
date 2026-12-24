# Least squares B-spline / Fourier solver for travelling patterns f(xi, x, y), x = w1 - c tau, of the phase equation near the cone.
# scaled variables: X = 1 + delta*xi, W = sqrt(delta) w, Psi = -(1/2) ln X + delta^2 f, u = f_xi
# model 'L':  (u_tau - mu/X + 2 mu delta u + Lap f)(1 - 2 X delta u) - u (1 + 2 X^2 u_xi) = 0   (p -> infinity equation with deficit eta = 2 mu delta)
# delta = 0: u_tau - u - mu - 2 u u_xi + Lap f = 0
import numpy as np, time
from scipy.interpolate import BSpline
from scipy.linalg import cholesky_banded, cho_solve_banded, solveh_banded
class Pattern:
    def __init__(s,Nx,Ny,q,knots,deg=6,ng=4,glide=False,wx=None):
        s.Nx,s.Ny,s.q,s.deg,s.glide=Nx,Ny,q,deg,glide
        s.modes=[(n,m,t) for n in range(Nx+1) for m in range(Ny+1) for t in ((0,1) if n>0 else (0,)) if (not glide) or (n+m)%2==0]
        s.nm=len(s.modes); s.idx={k:i for i,k in enumerate(s.modes)}
        s.gx=max(4,3*Nx+2) if Nx>0 else 1; s.gy=max(3,(3*Ny)//2+2)
        if glide: s.gy=2*s.gy
        x=np.arange(s.gx)*2*np.pi/s.gx; y=(np.arange(s.gy)+.5)*np.pi/s.gy   # y in units of 1/q, even symmetry
        X,Y=np.meshgrid(x,y,indexing='ij'); X=X.ravel(); Y=Y.ravel(); s.xp,s.yp=X,Y
        n=np.array([k[0] for k in s.modes]); m=np.array([k[1] for k in s.modes]); t=np.array([k[2] for k in s.modes])
        cx=np.where(t==0,np.cos(np.outer(X,n)),np.sin(np.outer(X,n))); dcx=np.where(t==0,-n*np.sin(np.outer(X,n)),n*np.cos(np.outer(X,n)))
        cy=np.cos(np.outer(Y,m)); dcy=-m*q*np.sin(np.outer(Y,m))
        s.B=cx*cy; s.Bx=dcx*cy; s.By=cx*dcy; s.k2=n**2+(m*q)**2; s.Bl=-s.B*s.k2
        nrm=np.where(n==0,1.,.5)*np.where(m==0,1.,.5)
        s.P=(s.B/ nrm).T/len(X); s.nrm=nrm; s.n=n; s.m=m; s.t=t   # projection to mode coefficients
        s.Pw=(s.B/np.sqrt(nrm)).T/len(X)                            # orthonormal weighting for residuals
        s.set_knots(knots,ng)
    def set_knots(s,knots,ng=4):
        d=s.deg; s.br=np.asarray(knots,float); T=np.r_[[s.br[0]]*d,s.br,[s.br[-1]]*d]; s.T=T; s.ns=len(T)-d-1
        g,w=np.polynomial.legendre.leggauss(ng); h=np.diff(s.br); s.xi=(s.br[:-1,None]+h[:,None]*(g+1)/2).ravel(); s.wq=(h[:,None]*w/2).ravel()
        s.first=np.repeat(np.arange(len(h)),ng)                     # index of first active spline
        s.N=[np.zeros((len(s.xi),d+1)) for _ in range(4)]
        for j in range(s.ns):
            e=np.zeros(s.ns); e[j]=1.; sp=BSpline(T,e,d)
            for r in range(4):
                v=(sp if r==0 else sp.derivative(r))(s.xi)
                for a in range(d+1):
                    sel=s.first+a==j; s.N[r][sel,a]=v[sel]
        s.act=s.first[:,None]+np.arange(d+1)
    def ev(s,C,r=0,at=None):
        """modes of the r-th xi derivative; C has shape (ns, nm)"""
        if at is None: return np.einsum('ia,iab->ib',s.N[r],C[s.act])
        sp=BSpline(s.T,C,s.deg); return (sp if r==0 else sp.derivative(r))(np.atleast_1d(at))
    def fit(s,fun):
        """least squares spline fit of modes given as function xi -> (len(xi), nm)"""
        V=fun(s.xi); A=np.zeros((len(s.xi),s.ns)); 
        for a in range(s.deg+1): A[np.arange(len(s.xi)),s.first+a]=s.N[0][:,a]
        return np.linalg.lstsq(A,V,rcond=None)[0]
def model_L(p,f,u,uz,ux,lap,xi,par):
    c,mu,de,nu=par['c'],par['mu'],par['delta'],par.get('nu',0.)
    X=1+de*xi; G=-c*ux-mu/X+2*mu*de*u+lap; H=1-2*X*de*u; E=G*H-u*(1+2*X*X*uz)
    # derivatives of E w.r.t. (lap f), u, u_x, u_xi, and c
    return E,{'lap':H,'u':2*mu*de*H-2*X*de*G-(1+2*X*X*uz),'ux':-c*H,'uz':-2*X*X*u,'c':-ux*H}
class LSQ:
    def __init__(s,pat,par,model=model_L,bc=None,wt=None,free_c=False,nu=0.):
        s.p,s.par,s.model,s.bc,s.wt,s.free_c=pat,dict(par),model,bc,wt,free_c
    def assemble(s,C,jac=True):
        p=s.p; nm=p.nm; d=p.deg; F=p.ev(C,0); U=p.ev(C,1); UZ=p.ev(C,2); par=s.par; nu=par.get('nu',0.)
        f=F@p.B.T; u=U@p.B.T; uz=UZ@p.B.T; ux=U@p.Bx.T; lap=F@p.Bl.T
        xi=p.xi[:,None]; E,dE=s.model(p,f,u,uz,ux,lap,xi,par); w=np.sqrt(p.wq*(1. if s.wt is None else s.wt(p.xi)))[:,None]
        if nu: UZZ=p.ev(C,3); E=E+nu*(UZZ@p.B.T)*s.par.get('nuw',lambda z:1.)(xi)
        R=(E@p.Pw.T)*w; r2=np.sum(R**2)
        s.Rloc=np.sqrt(np.sum(R**2,1)/p.wq)
        bc=s.bc(p,C,par) if s.bc else []
        for (rows,vals) in bc: r2+=np.sum(vals**2)
        if not jac: return r2
        nb=(d+1)*nm; N=p.ns*nm; bw=nb; H=np.zeros((bw,N+0)); g=np.zeros(N); gc=0.; Hc=np.zeros(N); hcc=0.
        blk=np.zeros((len(p.br)-1,nb,nb)); 
        nx=u.shape[1]; ng=len(p.xi)//(len(p.br)-1); Nm=np.stack(p.N[:4],-1)      # (points, d+1, 4)
        e={k:np.broadcast_to(v,u.shape) for k,v in dE.items()}
        for k in range(len(p.br)-1):
            Ts=np.empty((ng*nm,nb)); rs=np.empty(ng*nm); tcs=np.empty(ng*nm)
            for a in range(ng):
                i=k*ng+a
                A=np.empty((4 if nu else 3,nm,nm)); A[0]=(p.Pw*e['lap'][i])@p.Bl; A[1]=(p.Pw*e['u'][i])@p.B+(p.Pw*e['ux'][i])@p.Bx; A[2]=(p.Pw*e['uz'][i])@p.B
                if nu: A[3]=nu*s.par.get('nuw',lambda z:1.)(p.xi[i])*(p.Pw@p.B)
                Ts[a*nm:(a+1)*nm]=np.tensordot(Nm[i][:,:len(A)],A,1).transpose(1,0,2).reshape(nm,nb)*w[i]; rs[a*nm:(a+1)*nm]=R[i]
                if s.free_c: tcs[a*nm:(a+1)*nm]=(p.Pw@e['c'][i])*w[i]
            blk[k]=Ts.T@Ts; g[k*nm:k*nm+nb]+=Ts.T@rs
            if s.free_c: Hc[k*nm:k*nm+nb]+=Ts.T@tcs; hcc+=tcs@tcs; gc+=tcs@rs
        for k in range(len(blk)):
            b=blk[k]; o=k*nm
            for j in range(nb): H[:nb-j,o+j]+=b[j:,j]
        for (rows,vals) in bc:
            # rows: list of (sparse index array, coefficient array) per scalar condition
            for (ix,co),v in zip(rows,vals):
                g[ix]+=co*v
                for a in range(len(ix)):
                    for b in range(len(ix)):
                        if ix[a]>=ix[b]: H[ix[a]-ix[b],ix[b]]+=co[a]*co[b]
        return r2,H,g,(Hc,hcc,gc)
    def solve(s,C,it=200,lam=1e-6,tol=1e-24,verbose=True,scale=None,tmax=45.,every=1):
        p=s.p; nm=p.nm; t0=time.time(); r2,H,g,cc=s.assemble(C); hist=[r2]
        for k in range(it):
            ok=False
            for tr in range(12):
                Hd=H.copy(); Hd[0]+=lam*(H[0]+1e-8*H[0].max())
                try: L=cholesky_banded(Hd,lower=True,check_finite=False)
                except np.linalg.LinAlgError: lam=max(lam*10,1e-14); continue
                dx=cho_solve_banded((L,True),-g,check_finite=False); dc=0.
                if s.free_c:
                    z=cho_solve_banded((L,True),cc[0],check_finite=False); dc=-(cc[2]+cc[0]@dx)/(cc[1]*(1+lam)-cc[0]@z); dx=dx-z*dc
                C1=C+dx.reshape(C.shape); c0=s.par['c']; s.par['c']=c0+dc; q2=s.assemble(C1,jac=False)
                if np.isfinite(q2) and q2<r2: ok=True; break
                s.par['c']=c0; lam*=8
            if not ok: break
            C=C1; lam=max(lam/8,1e-13); r2,H,g,cc=s.assemble(C); hist.append(r2)
            if verbose and k%every==0: print(f"   it {k} res {np.sqrt(r2):.3e} lam {lam:.1e} step {np.abs(dx).max():.2e} c {s.par['c']:.4f} [{time.time()-t0:.1f}s]",flush=True)
            if time.time()-t0>tmax: break
            if r2<tol or (len(hist)>4 and hist[-4]-hist[-1]<1e-4*hist[-1]): break
        return C,np.sqrt(r2)
