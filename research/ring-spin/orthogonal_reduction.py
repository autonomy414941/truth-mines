"""Check the transverse elliptic system, including at simple f=0.
The two solution tests use genuine nonzero two-spin parameters.
The last jet has angular dependence, so intrinsic vertical Ricci matters.
"""
from stationary_lift import *
a,b,t=s.symbols("a b t",real=True)
z=(x,y,t,a,b)
I,V=range(2),range(3)
def can(G): return G.applyfunc(s.cancel) if hasattr(G,"applyfunc") else s.cancel(G)
def check(name,g,p,seed,ergo):
    p={**p,t:0,a:0,b:0}
    def ev(G): return simp(G.subs(p))
    def gram(active,axes):
        @cache
        def dj(*idx):
            q=active
            for j in idx:q=q.diff(axes[j])
            return ev(q)
        return dj
    h=gram(g[:2,:2],z[:2])
    k=gram(g[2:,2:],z)
    u,v=simp(h().inv()),simp(k().inv())
    assert h()[0,0]>0 and h().det()>0 and k().det()<0
    T=M([1,0,0])
    tau=k()*T
    f=-k()[0,0]
    if ergo:eq(f)
    df=M([-k(i)[0,0] for i in I])
    assert F(df.dot(u*df))>0
    S=[simp(v*k(i)/2) for i in I]
    d=M([q.trace() for q in S])
    Hess=simp(M(2,2,lambda i,j:(v*k(i,j)/2-2*S[i]*S[j]).trace()))
    tr=simp(M(2,2,lambda i,j:(S[i]*S[j]).trace()))

    def curvature(m):
        m0=m()
        n=m0.rows
        R=range(n)
        B=simp(m0.inv())
        def gamma(j,L):return M(n,n,lambda p,r:L(j)[p,r]+L(r)[p,j]-L(p)[j,r])/2
        C=[simp(B*gamma(i,m)) for i in R]
        D=[[simp(B*(gamma(i,lambda a:m(a,j))-m(j)*C[i])) for j in R] for i in R]
        Ric=simp(M(n,n,lambda i,j:sum(D[i][l0][l0,j]-D[l0][i][l0,j]+
                      (C[l0]*C[i])[l0,j]-(C[i]*C[l0])[l0,j] for l0 in R)))
        return C,Ric,F((B*Ric).trace())
    con,Rh,sc=curvature(h)
    Rv,sv=(s.zeros(3),s.S.Zero) if seed else curvature(lambda *ii:k(*(2+i for i in ii)))[1:]
    Ric=s.zeros(5) if seed else curvature(gram(g,z))[1]
    for i in I:
        for j in I:
            Hess[i,j]-=sum(con[i][l0,j]*d[l0] for l0 in I)
    eq(can(Rh-Hess-tr-Ric[:2,:2]))
    Fv=F(sc-(u*tr).trace()+d.dot(u*d))
    eq(can(Fv-sv-(u*Ric[:2,:2]).trace()+(v*Ric[2:,2:]).trace()))
    if f!=0:eq(can(2*f*Rv-sv*(f*k()+tau*tau.T)))
    else:eq(sv)
    resid=2*Rv-2*Ric[2:,2:]
    for i in I:
        for j in I:resid+=u[i,j]*(k(i)*v*k(j)-d[i]*k(j)-k(i,j)+sum((con[i][l0,j]*k(l0) for l0 in I),s.zeros(3)))
    eq(can(resid))
    if seed:
        L=M.vstack(M.hstack(s.zeros(2),M.vstack(*(k(i)[0,:] for i in I))),
            M.hstack(-M.hstack(*(k(i)[:,0] for i in I)),s.zeros(3)))
        inv=s.diag(u,v)
        P=simp(inv*L*inv*df.col_join(s.zeros(3,1)))
        Q=simp(inv*M(list(star(s.diag(h(),k()),inv,4,
            {K:L[i,j]*L[q,r]-L[i,q]*L[j,r]+L[i,r]*L[j,q] for K in combinations(range(5),4)
             for i,j,q,r in [K]}).values())))
        eq(P[:2,0]);eq(Q[:2,0])
        assert F(M.hstack(T,P[2:,0],Q[2:,0]).det())!=0
    if ergo:
        # Principal part of delta Fv on the tensor square of T-flat.
        D=v*tau*tau.T/2
        eq(can(M([-(S[i]*D).trace()*2+2*d[i]*D.trace() for i in I])-df/2))
        eq(can(D.trace()))
    print(name,"f",s.N(f,6),"Ric(V) scalar",s.N(sv,7),"HH, VV and trace OK", "order 1/2 OK" if ergo else "",flush=True)

if __name__=="__main__":
    for name,g,C,p in tests():
        g=simp(g.subs({h0:p[h0] for h0 in (n,l) if h0 in p}).extract([1,2,0,3,4],[1,2,0,3,4]))
        limit={x:Q(3,4),y:Q(33,4)} if name=="MP" else {x:0,y:F((-(1+l*l-n*n)/(2*l)).subs(p))}
        check(name,g,p,True,False)
        check(name,g,limit,True,True)
    h=M([[1+y, x*y],[x*y,2+x]])
    k=M([[-x,1+x*a,x*b],[1+x*a,1+y+b*b,a+b],[x*b,a+b,2+x*y+a*a]])
    for f in (Q(-1,7),Q(1,7),s.S.Zero):
        check("varying fiber",s.diag(h,k),{x:f,y:Q(1,11)},False,f==0)
