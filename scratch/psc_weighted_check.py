"""Check Prop 4.1 (eqs 4.3, 4.4, 4.5) by truncated Taylor jets on random metrics (no finite differences)."""
import itertools, sys, numpy as np
from math import factorial
def run(d, seed, mode, ORD=3):
    rng=np.random.default_rng(seed)
    idx=[m for m in itertools.product(range(ORD+1),repeat=d) if sum(m)<=ORD]; pos={m:i for i,m in enumerate(idx)}; K=len(idx)
    mt=[(i,j,pos[tuple(a+b for a,b in zip(idx[i],idx[j]))]) for i in range(K) for j in range(K) if sum(idx[i])+sum(idx[j])<=ORD]
    I,J,L=map(np.array,zip(*mt))
    def mul(a,b):
        o=np.zeros(K); np.add.at(o,L,a[I]*b[J]); return o
    def const(c): o=np.zeros(K); o[0]=c; return o
    def comp(derivs,a):            # sum derivs[k]/k! (a-a0)^k
        h=a.copy(); h[0]=0; o=const(derivs[0]); p=const(1.)
        for k in range(1,ORD+1): p=mul(p,h); o=o+derivs[k]/factorial(k)*p
        return o
    def powr(a,s):
        x=a[0]; ds=[]; c=1.
        for k in range(ORD+1): ds.append(c*x**(s-k)); c*=(s-k)
        return comp(ds,a)
    inv=lambda a:powr(a,-1.); sqrt=lambda a:powr(a,.5)
    def diff(a,i):
        o=np.zeros(K)
        for m,k in pos.items():
            if m[i]>0:
                mm=list(m); mm[i]-=1; o[pos[tuple(mm)]]+=m[i]*a[k]
        return o
    def matinv_det(G):
        n=len(G); A=[[G[i][j].copy() for j in range(n)]+[const(float(i==j)) for j in range(n)] for i in range(n)]; det=const(1.)
        for c in range(n):             # SPD: no pivoting needed
            pv=A[c][c]; det=mul(det,pv); ip=inv(pv); A[c]=[mul(ip,x) for x in A[c]]
            for r in range(n):
                if r!=c:
                    fct=A[r][c].copy(); A[r]=[x-mul(fct,y) for x,y in zip(A[r],A[c])]
        return [row[n:] for row in A],det
    D_=lambda a,i: diff(a,i) if i<d else np.zeros(K)   # extra coordinate = circle, invariant
    def christ(G):
        n=len(G); Gi,_=matinv_det(G); dG=[[[D_(G[i][j],k) for k in range(n)] for j in range(n)] for i in range(n)]
        return Gi,[[[sum(.5*mul(Gi[a][l],dG[l][b][c]+dG[l][c][b]-dG[b][c][l]) for l in range(n)) for c in range(n)] for b in range(n)] for a in range(n)]
    def scal(G):
        n=len(G); Gi,Ga=christ(G); s=0.
        for b in range(n):
            for c in range(n):
                r=0.
                for a in range(n):
                    r+=D_(Ga[a][b][c],a)[0]-D_(Ga[a][b][a],c)[0]
                    for e in range(n): r+=Ga[a][a][e][0]*Ga[e][b][c][0]-Ga[a][c][e][0]*Ga[e][b][a][0]
                s+=Gi[b][c][0]*r
        return s
    B=rng.normal(size=(d,d)); g0=B@B.T+np.eye(d)
    G=[[None]*d for _ in range(d)]
    for i in range(d):
        for j in range(i,d):
            x=.4*rng.normal(size=K); x[0]=g0[i,j]; G[i][j]=G[j][i]=x
    f=rng.normal(size=K); df=[diff(f,i) for i in range(d)]
    Gi,det=matinv_det(G)
    grad=[sum(mul(Gi[i][j],df[j]) for j in range(d)) for i in range(d)]
    t2=sum(mul(grad[i],df[i]) for i in range(d)); t=sqrt(t2); t0=t[0]
    if mode=='N1': nd=[1.,0,0,0]
    else:
        c=rng.normal(size=4)*.3; e=np.exp(c[0]); nd=[e,e*c[1],e*(c[1]**2+c[2]),e*(c[1]**3+3*c[1]*c[2]+c[3])]  # arbitrary 3-jet of log N
    N=comp(nd,t); p=t0*nd[1]/nd[0]
    Nt=mul(N,t); v=powr(const(1.)+mul(Nt,Nt),-.5); r=mul(v,Nt); vN=mul(v,N)
    U=[mul(vN,x) for x in grad]; sd=sqrt(det); isd=inv(sd)
    D=-sum(mul(isd,diff(mul(sd,U[i]),i)) for i in range(d))
    UD=sum(U[i][0]*diff(D,i)[0] for i in range(d))
    N2=mul(N,N); v2=mul(v,v)
    om=.5*rng.normal(size=K); dom=[diff(om,i) for i in range(d)]
    r2p=(1+p)*(v[0]**2-p*r[0]**2)
    if p<0 or p*(N[0]*t0)**2>1: return None
    def lap(Gm,h):                      # Laplacian at the point
        n=len(Gm); Gi_,Ga_=christ(Gm); dh=[diff(h,i) for i in range(n)]
        return sum(Gi_[i][j][0]*(diff(dh[i],j)[0]-sum(Ga_[k][i][j][0]*dh[k][0] for k in range(n))) for i in range(n) for j in range(n)), sum(Gi_[i][j][0]*dh[i][0]*dh[j][0] for i in range(n) for j in range(n))
    Gh=[[G[i][j]+mul(N2,mul(df[i],df[j])) for j in range(d)] for i in range(d)]
    lv=comp([np.log(v[0]),1/v[0],-1/v[0]**2,2/v[0]**3],v); omh=om+lv
    l1,g1=lap(Gh,omh); l0,gg0=lap(G,om)
    lhs=(scal(Gh)-2*l1-g1)-(scal(G)-2*l0-gg0)
    H=D-sum(mul(U[i],dom[i]) for i in range(d))
    Uat=lambda h:sum(U[i][0]*diff(h,i)[0] for i in range(d))
    q1=Uat(r)/r[0]
    rhs=H[0]**2-2*Uat(H)+q1**2+(H[0]+Uat(om)+q1)**2/(d-1)
    return (lhs-rhs)/(1+abs(lhs))
d=int(sys.argv[1]); n=int(sys.argv[2])
R=[x for x in (run(d,77000*d+s,'gen') for s in range(n)) if x is not None]
print(f"(4.11) d={d}: admissible {len(R)}/{n}, min(lhs-rhs)/(1+|lhs|) = {min(R):.3e}, median = {np.median(R):.3e}")
