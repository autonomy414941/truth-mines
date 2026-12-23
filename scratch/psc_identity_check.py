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
    Gp=[[G[i][j]+mul(N2,mul(df[i],df[j])) for j in range(d)]+[np.zeros(K)] for i in range(d)]+[[np.zeros(K)]*d+[v2]]
    lhs=scal(Gp)-scal(G)
    g=np.array([[G[i][j][0] for j in range(d)] for i in range(d)])
    e1=np.array([x[0] for x in grad])/t0; fr=[e1]
    for k in range(d):                  # g-orthonormal completion
        w=np.eye(d)[k]
        for u in fr: w=w-(u@g@w)*u
        nn=w@g@w
        if nn>1e-10 and len(fr)<d: fr.append(w/np.sqrt(nn))
    E=np.array(fr); assert np.allclose(E@g@E.T,np.eye(d))
    _,Ga=christ(G)
    H=np.array([[diff(df[i],j)[0]-sum(Ga[a][i][j][0]*df[a][0] for a in range(d)) for j in range(d)] for i in range(d)])
    He=E@H@E.T; C=He[1:,1:]/t0; Al=E@np.array([diff(t,i)[0] for i in range(d)])/t0
    e1r=e1@np.array([diff(r,i)[0] for i in range(d)]); r0,v0,D0=r[0],v[0],D[0]
    rhs=D0**2-2*UD+r0**2*(C**2).sum()+e1r**2+2*r0**2*(1+p)*(v0**2-p*r0**2)*(Al[1:]**2).sum()
    out=[abs(lhs-rhs)/(1+abs(lhs))]
    if mode=='N1':                       # (4.4): II = -v Hess f for the ordinary graph, norm in graph metric
        gi=np.linalg.inv(g); U0=np.array([x[0] for x in U]); P=gi-np.outer(U0,U0); II=v0*H
        out.append(abs(lhs-(np.trace(P@II@P@II)+D0**2-2*UD))/(1+abs(lhs)))
    Gpi=np.linalg.inv(np.array([[Gp[i][j][0] for j in range(d)] for i in range(d)])); U0=np.array([x[0] for x in U])
    out.append(abs(Gpi-(np.linalg.inv(g)-np.outer(U0,U0))).max())
    out.append(abs(np.linalg.det(np.array([[Gp[i][j][0] for j in range(d+1)] for i in range(d+1)]))/np.linalg.det(g)-1))
    # negative control: wrong coefficient on last term must fail
    bad=rhs-2*r0**2*(1+p)*(v0**2-p*r0**2)*(Al[1:]**2).sum()*.5
    return max(out),abs(lhs-bad)/(1+abs(lhs)),lhs
d=int(sys.argv[1]); mode=sys.argv[2]; n=int(sys.argv[3])
R=[run(d,1000*d+s,mode) for s in range(n)]
print(f"d={d} N={mode:4s} trials={n} max rel err={max(x[0] for x in R):.2e}  control(median err)={np.median([x[1] for x in R]):.2e}  |dScal| median={np.median([abs(x[2]) for x in R]):.2e}")
