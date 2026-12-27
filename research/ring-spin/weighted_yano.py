"""Weighted stationary Yano identity, including flux and graph change."""
import sympy as s
from itertools import product
from functools import cache
from ring_metric import g as ps, x,y,l,n

M,Q=s.Matrix,s.Rational
ax=range(4)
def simp(x):return x.applyfunc(s.factor) if hasattr(x,"applyfunc") else s.factor(x)
def dot(v,w):return (v.T*w)[0]
def normal_test(name,met,pt,tilted,callback=None):
    change=s.eye(5)
    if tilted:
        change[0,1]=-Q(1,16)
        change[0,2]=Q(1,12)
    @cache
    def metric(*ii):
        if any(i>=2 for i in ii):return s.zeros(5)
        z=met
        for i in ii:z=z.diff((x,y)[i])
        return simp(change.T*z.subs(pt)*change)
    def h(*ii):return metric(*ii)[1:,1:]
    def beta(*ii):return metric(*ii)[1:,0]
    H=h()
    G=simp(H.inv())
    assert all(H[0:i,0:i].det()>0 for i in range(1,5))
    DG=[simp(-G*h(i)*G) for i in ax]
    @cache
    def connection(*ii):
        return [M(4,4,lambda a,j:simp(sum((G[a,b]*(h(i,*ii)[b,j]+h(j,*ii)[b,i]-h(b,*ii)[i,j])+
            (DG[ii[0]][a,b]*(h(i)[b,j]+h(j)[b,i]-h(b)[i,j]) if ii else 0))/2 for b in ax))) for i in ax]
    GAM=connection()
    X=simp(G*beta())
    DX=[simp(G*(beta(i)-h(i)*X)) for i in ax]
    DDX=[[simp(G*(beta(i,j)-h(i,j)*X-h(i)*DX[j]-h(j)*DX[i])) for j in ax] for i in ax]
    # N^2, d log N, partial derivatives
    V=simp(dot(beta(),X)-metric()[0,0])
    assert V>0
    D=simp(M([dot(beta(i),X)+dot(beta(),DX[i])-metric(i)[0,0] for i in ax]))
    DD=simp(M(4,4,lambda i,j:dot(beta(i,j),X)+dot(beta(i),DX[j])+dot(beta(j),DX[i])
                       +dot(beta(),DDX[i][j])-metric(i,j)[0,0]))
    u=simp(D/(2*V))
    Du=simp(DD/(2*V)-2*u*u.T)
    # Nk instead of k
    cols=lambda c:M.hstack(*c)
    sym=lambda C:simp((C+C.T)/2)
    C=simp(cols([DX[i]+GAM[i]*X for i in ax]))
    B=sym(H*C)
    DB=[]
    for i in ax:
        dC=cols([DDX[i][j]+connection(i)[j]*X+GAM[j]*DX[i] for j in ax])
        DB.append(sym(h(i)*C+H*dC))
    if tilted: assert simp(dot(u,X))!=0
    else:
        assert simp(dot(u,X))==0 and simp(C.trace())==0
    print(name,"tilt",tilted,"N2",s.N(V,8),"D_X log N",s.N(dot(u,X),8),flush=True)

    if callback is not None:
        return callback(name, tilted, H, G, h, DG, GAM, connection, X, DX, V, u, Du, B, DB)
    for trial in (0,1):
        # Freely chosen second jets of F and Y. Trial 0 is an exact axis.
        F=M([2,-1,3,2]) if trial else s.zeros(4,1)
        DF=M(4,4,lambda i,j:i*j+1) if trial else s.zeros(4)
        Y=M([2,-3,1,4]) if trial else M([0,0,2,-3])
        DY=[M([i*j-2*j+i+1 for j in ax]) if trial else s.zeros(4,1) for i in ax]
        DDY=[[M([i+j+2*k for k in ax]) if trial else s.zeros(4,1) for j in ax] for i in ax]
        dY=simp(cols([DY[i]+GAM[i]*Y for i in ax]))
        d= dY.trace()
        S=sym(H*dY)
        A=simp((dY.T*H-H*dY)/2)
        Z=simp(dY*X-C*Y)
        if not trial:
            assert S.is_zero_matrix and Z.is_zero_matrix and dot(u,Y)==0 and d==0
        norm=lambda U:simp((G*U*G*U.T).trace())
        L=simp(dot(Y,H*Y))
        W=simp(B*Y)
        DFN=simp(sum(G[i,j]*(DF[i,j]-(F.T*GAM[i])[j]+u[i]*F[j]) for i,j in product(ax,repeat=2)))
        # Sums momentarily normalized by w = N exp(-2F)
        U=simp(dY*Y-(d+dot(u,Y))*Y+dot(Y,W)*X/V+L*G*F)
        flow=0
        for i in ax:
            deriv=simp(cols([DDY[i][j]+connection(i)[j]*Y+GAM[j]*DY[i] for j in ax]))
            part=deriv*Y+dY*DY[i]-(deriv.trace()+dot(Du[:,i],Y)+dot(u,DY[i]))*Y-(d+dot(u,Y))*DY[i]
            part+=(2*dot(DY[i],W)+dot(Y,DB[i]*Y)-2*u[i]*dot(Y,W))*X/V+dot(Y,W)*DX[i]/V
            part+=(dot(Y,h(i)*Y)+2*dot(DY[i],H*Y))*G*F+L*(DG[i]*F+G*DF[:,i])
            flow+=part[i]+(GAM[i]*U)[i]+(u[i]-2*F[i])*U[i]
        bulk=norm(S)+dot(u,Y)**2+2*dot(W,G*W+Z-dot(F,X)*Y)/V+L*DFN
        bulk-=dot(F,Y)**2+(d+dot(u-F,Y))**2+norm(A+H*Y*F.T-F*Y.T*H)
        assert simp(flow-bulk)==0, simp(flow-bulk)
        print("  exact divergence",trial,s.N(simp(flow),8),flush=True)

def run(callback=None):
    a,b,mu=2,1,10
    rho=y+a*a*(1-x)+b*b*x
    t=M([1,0,0,-a*x,-b*(1-x)])
    mp=s.diag(-1,rho/(4*x*(1-x)),rho/(4*((y+a*a)*(y+b*b)-mu*y)),
              (y+a*a)*x,(y+b*b)*(1-x))+mu/rho*t*t.T
    for label,met,pt in [("MP",mp,{x:Q(3,4),y:5}),("PS",ps,{x:Q(-1,3),y:Q(-11,5),l:Q(667,1000),n:Q(1,9)})]:
        for tilt in (False,True):normal_test(label,met,pt,tilt,callback)

if __name__=="__main__":
    run()
