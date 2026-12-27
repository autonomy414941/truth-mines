"""Six dimensional stationary lift retaining the full twist. Exact point tests."""
from itertools import combinations
import sympy as s
from functools import cache
from ring_metric import g as ps,x,y,l,n,H as HH
M,Q,F=s.Matrix,s.Rational,s.factor
def simp(A):return A.applyfunc(F) if hasattr(A,"applyfunc") else F(A)
def eq(A):assert all(F(a)==0 for a in (list(A) if hasattr(A,"applyfunc") else [A])),A
def parity(I):return (-1)**sum(int(i)>int(j) for a,i in enumerate(I) for j in I[a+1:])
def alter(D,I):
    if len(set(I))!=len(I):return s.S.Zero
    return parity(I)*D[tuple(sorted(I))]
def star(g,G,k,A):
    # A keyed by ascending tuples of length k
    D=range(g.rows)
    vol=F(s.sqrt(-F(g.det())))
    B={}
    for J in combinations(D,len(D)-k):
        I=tuple(i for i in D if i not in J)
        B[J]=F(vol*parity(I+J)*sum(simp(G.extract(I,K).det())*v for K,v in A.items() if v!=0))
    return B

def tests():
    a,b,mu=2,1,10
    rho=y+a*a*(1-x)+b*b*x
    t=M([1,0,0,-a*x,-b*(1-x)])
    mp=s.diag(-1,rho/(4*x*(1-x)),rho/(4*((y+a*a)*(y+b*b)-mu*y)),
              (y+a*a)*x,(y+b*b)*(1-x))+mu/rho*t*t.T
    # orientation t,x=sin^2,y=r^2,angles
    Cmp=M([0,0,0,-b*mu*x/rho,-a*mu*(1-x)/rho,1])
    S=s.sqrt((1+n)**2-l**2)
    p=2*S*l*(1+x)*(1+l-n+2*n*y*(1-x)+n*(1-l-n)*x*y**2)/((1+n-l)*HH(x,y))
    r=2*S*l*s.sqrt(n)*x*(y**2-1)/HH(x,y)
    Cps=M([0,0,0,-r,p,1])
    for label,met,C,pt in [("MP",mp,Cmp,{x:Q(3,4),y:5}),
                            ("PS",ps,Cps,{x:Q(-1,3),y:Q(-11,5),l:Q(667,1000),n:Q(1,9)})]:
        yield label,met,C,pt

def compute(name,g,C,pt):
    I,J=range(5),range(6)
    co=[None,x,y,None,None,None]
    def diff(a,i): return a.diff(co[i]) if co[i] else a*0
    def val(a):return simp(a.subs(pt))
    @cache
    def at(*idx):
        u=g
        for i in idx:u=diff(u,i)
        return val(u)
    m=at()
    inv=simp(m.inv())
    dT={(i,j):at(i)[j,0]-at(j)[i,0] for i,j in combinations(I,2)}
    S=star(m,inv,2,dT)
    O=M(5,5,lambda i,j:alter(S,(0,i,j)))
    E=M.hstack(*[val(diff(C,i)) for i in I])
    eq(E[:5,:5].T-E[:5,:5]-O)
    W=1+g[0,0]
    U=g[:,0].col_join(s.zeros(1,1))
    G=W*s.diag(g,0)+ (C*C.T-(1+W)*U*U.T)/W
    @cache
    def A(*idx):
        if any(not co[i] for i in idx):return s.zeros(6)
        u=G
        for i in idx:u=diff(u,i)
        return val(u)
    h=A()
    hi=simp(h.inv())
    eq(h.det()-m.det()*val(W)**2)
    eq(hi[0,0]-(inv[0,0]+1+val(W))/val(W))
    for sign in [1,-1]:eq(h[0,0]+2*sign*h[0,5]+h[5,5]-1)
    B=(C*U.T-U*C.T)/W
    db=[val(diff(B,i)) for i in J]
    H={K:F((S.get(K,0))-sum(db[i][j,k] for i,j,k in [K,K[1:]+K[:1],K[2:]+K[:2]])) for K in combinations(J,3)}
    dual=star(h,hi,3,H)
    sg=next(F(dual[k]/a) for k,a in H.items() if a)
    assert sg == -1
    for k,a in H.items():eq(sg*dual[k]-a)
    HH=[M(6,6,lambda j,k:alter(H,(i,j,k))) for i in J]
    for i,j in [(0,5),(5,0)]:eq(HH[i]-M(6,6,lambda k,p:A(k)[p,j]-A(p)[k,j]))
    print(name,"twist OK, magnetic sign",sg,"det, temporal covector, and both unit fields OK",flush=True)
    raised=[simp(hi*H0*hi) for H0 in HH]
    stress=simp(M(6,6,lambda i,j:(HH[i]*raised[j].T).trace()/4))
    B=simp(hi*stress)
    L=F((B*B)[0,0])
    eq(B*B-L*s.eye(6))
    assert B.extract([3,4],[0,5]).rank()==2
    Z=M(5,5,lambda i,j:alter(dT,(i,j)))
    df=Z[0,:].T
    P=simp(inv*Z*inv*df)
    w4={K:2*(Z[i,j]*Z[k,p]-Z[i,k]*Z[j,p]+Z[i,p]*Z[j,k]) for K in combinations(I,4)
        for i,j,k,p in [K]}
    V=simp(inv*M(list(star(m,inv,4,w4).values()))/2)
    eq(Z*V)
    eq(df.dot(P))
    eq(df.dot(V))
    eq(V.dot(m*P))
    eq((B[1:5,0]*val(W)**4-P[1:,0]).applyfunc(s.cancel))
    eq((B[1:5,5]*val(W)**4-V[1:,0]).applyfunc(s.cancel))
    print(name,"two projected Ricci currents agree with seed currents")
    print(name,"stress square",s.N(L,10),"rotational rank",B.extract([3,4],[0,5]).rank(),flush=True)
    @cache
    def gl(i,l0=-1):
        return M(6,6,
              lambda k,j: F((A(i)[k,j]+A(j)[k,i]-A(k)[i,j])/2) if l0==-1 else
                             F((A(i,l0)[k,j]+A(j,l0)[k,i]-A(k,l0)[i,j])/2))
    gam=[simp(hi*gl(i)) for i in J]
    @cache
    def dg(i,j):return simp(hi*(gl(i,j)-A(j)*gam[i])) if co[j] else s.zeros(6)
    ric=simp(M(6,6,lambda i,j:sum(dg(i,k)[k,j]-dg(k,i)[k,j]+
                    (gam[k]*gam[i])[k,j]-(gam[i]*gam[k])[k,j] for k in J)))
    eq(ric-stress)
    print(name,"Ricci=H^2/4 in all components",flush=True)
if __name__=="__main__":
    for case in tests():compute(*case)
