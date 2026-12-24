# matrix-free Gauss-Newton / LM with conjugate gradients, preconditioned by a stale banded Cholesky factor
import numpy as np, time
import scipy.sparse as sp
from scipy.linalg import cholesky_banded, cho_solve_banded
from solver import LSQ
class Fast(LSQ):
    def _state(s,C):
        p,par=s.p,s.par; nu=par.get('nu',0.); F=p.ev(C,0); U=p.ev(C,1); UZ=p.ev(C,2)
        xi=p.xi[:,None]; E,dE=s.model(p,F@p.B.T,U@p.B.T,UZ@p.B.T,U@p.Bx.T,F@p.Bl.T,xi,par); s.w=np.sqrt(p.wq*(1. if s.wt is None else s.wt(p.xi)))[:,None]
        R=E@p.Pw.T
        if nu: R=R+nu*p.ev(C,3)*np.sqrt(p.nrm)
        s.Rloc=np.sqrt(np.sum(R**2,1)); R=R*s.w; bc=s.bc(p,C,par) if s.bc else []
        rows,vals=bc[0] if bc else ([],np.zeros(0)); s.vals=vals; s.rows=rows
        return R,dE,vals
    def cost(s,C): R,_,v=s._state(C); return np.sum(R**2)+np.sum(v**2)
    def _bcmat(s):
        ii=np.concatenate([np.full(len(ix),k) for k,(ix,co) in enumerate(s.rows)]); jj=np.concatenate([ix for ix,co in s.rows]); cc=np.concatenate([co for ix,co in s.rows])
        return sp.csr_matrix((cc,(ii,jj)),shape=(len(s.rows),s.p.ns*s.p.nm))
    def lin(s,C):
        p=s.p; R,dE,vals=s._state(C); e={k:np.broadcast_to(v,(len(p.xi),p.B.shape[0])) for k,v in dE.items()}; w=s.w; nu=s.par.get('nu',0.); Bc=s._bcmat(); q=np.sqrt(p.nrm)
        def J(v):
            V=v.reshape(p.ns,p.nm); F=p.ev(V,0); U=p.ev(V,1); UZ=p.ev(V,2); z=e['lap']*(F@p.Bl.T)+e['u']*(U@p.B.T)+e['ux']*(U@p.Bx.T)+e['uz']*(UZ@p.B.T); y=z@p.Pw.T
            if nu: y=y+nu*p.ev(V,3)*q
            return (y*w).ravel(),Bc@v
        def Jt(y,b):
            Y=y.reshape(len(p.xi),p.nm)*w; z=Y@p.Pw; g0=(z*e['lap'])@p.Bl; g1=(z*e['u'])@p.B+(z*e['ux'])@p.Bx; g2=(z*e['uz'])@p.B; G=np.zeros((p.ns,p.nm)); g3=nu*Y*q if nu else None
            for a in range(p.deg+1):
                t=p.N[0][:,a:a+1]*g0+p.N[1][:,a:a+1]*g1+p.N[2][:,a:a+1]*g2
                if nu: t=t+p.N[3][:,a:a+1]*g3
                np.add.at(G,p.first+a,t) if False else s._acc(G,a,t)
            return G.ravel()+Bc.T@b
        tc=((e['c']@p.Pw.T)*w).ravel() if s.free_c else None
        return R.ravel(),vals,J,Jt,tc
    def _acc(s,G,a,t):
        p=s.p; ng=len(p.xi)//(len(p.br)-1); G[a:a+len(p.br)-1]+=t.reshape(-1,ng,t.shape[1]).sum(1)
    def factor(s,C,lam):
        _,H,_,_=s.assemble(C); s.dg=H[0].copy()+1e-8*H[0].max(); Hd=H.copy(); Hd[0]+=lam*s.dg; s.L=cholesky_banded(Hd,lower=True,check_finite=False,overwrite_ab=True); s.lamf=lam
    def solve(s,C,it=60,lam=1e-7,rtol=1e-6,tmax=20.,verbose=False,cgmax=60,keep=False,atol=1e-10):
        t0=time.time(); n=s.p.ns*s.p.nm
        if not (keep and hasattr(s,'L')): s.factor(C,max(lam,1e-10)); s.nfac=1
        c2=s.cost(C); k=0; stall=0
        while k<it and time.time()-t0<tmax:
            r,b,J,Jt,tc=s.lin(C); g=Jt(r,b)
            if s.free_c: gc=tc@r
            def A(v): y,z=J(v); return Jt(y,z)+lam*s.dg*v
            def cg(rhs):
                x=np.zeros(n); rr=rhs.copy(); z=cho_solve_banded((s.L,True),rr,check_finite=False); q=z.copy(); rz=rr@z; r0=rz; it_=0
                for it_ in range(cgmax):
                    Aq=A(q); a=rz/(q@Aq); x+=a*q; rr-=a*Aq; z=cho_solve_banded((s.L,True),rr,check_finite=False); rz2=rr@z
                    if rz2<1e-4*r0: break
                    q=z+(rz2/rz)*q; rz=rz2
                return x,it_
            dx,nc=cg(-g); dc=0.
            if s.free_c:
                h=Jt(tc,np.zeros(len(b))); z,_=cg(h); dc=-(gc+h@dx)/(tc@tc*(1+lam)-h@z); dx=dx-z*dc
            a=1.; ok=False
            for _ in range(5):
                c0=s.par['c']; s.par['c']=c0+a*dc; q2=s.cost(C+a*dx.reshape(C.shape))
                if np.isfinite(q2) and q2<c2: ok=True; break
                s.par['c']=c0; a*=.4
            if verbose: print(f"    gn {k} cost {np.sqrt(c2):.3e}->{np.sqrt(q2):.3e} cg {nc} step {a:.2f} lam {lam:.0e} [{time.time()-t0:.1f}s]",flush=True)
            k+=1
            if not ok:
                if stall: break
                stall=1; lam=max(lam*30,1e-9); s.factor(C,lam); s.nfac+=1; continue
            stall=0; C=C+a*dx.reshape(C.shape); done=(c2-q2)<rtol*c2 or q2<atol**2; slow=(c2-q2)<.02*c2; c2=q2
            if a==1.: lam=max(lam*.2,1e-12)
            if done: break
            if nc>=cgmax-1: s.factor(C,lam); s.nfac+=1
            if slow and k>4: break
        return C,np.sqrt(c2)
