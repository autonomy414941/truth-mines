"""Trace of stationary evolution on codimension-two spatial level sets.

Compare a vertical angular plane and a mixed two-plane on both metrics.
No assumed symmetry of the latter, nor integrability of its complement.
"""
from functools import cache
from weighted_yano import run,simp,dot,s,ax,product,M,Q
pair=range(2)
def tr(A,B): return (A*B).trace()
def test(name,tilted,H,G,h,DG,GAM,conn,X,DX,V,u,Du,B,DB):
    @cache
    def ddG(i,j):
        return simp(-DG[j]*h(i)*G-G*h(i,j)*G-G*h(i)*DG[j])
    def gam(A,v):
        return sum((v[i]*A[i] for i in ax),s.zeros(4))
    for mix in [False,True]:
        R=M([[Q(1,4),Q(-1,7)],[Q(1,5),Q(1,6)]]) if mix else s.zeros(2)
        F=s.eye(2).row_join(-R)
        W=R.col_join(s.eye(2))
        L=simp(G*F.T)
        Mv=simp((W.T*H*W).inv())
        Mh=simp((F*L).inv())
        VG=simp(W*Mv*W.T)
        HG=simp(L*Mh*L.T)
        P=simp(VG*H)
        T=simp(HG*H)
        assert simp(VG+HG-G).is_zero_matrix
        dVG=[simp(-VG*h(i)*VG) for i in ax]
        E=[simp(F*DG[i]*F.T) for i in ax]
        ell=simp(M([tr(Mh,U)/2 for U in E]))
        dell=simp(M(4,4,lambda i,j:(tr(Mh,F*ddG(i,j)*F.T)-tr(Mh*E[i]*Mh,E[j]))/2))
        c=sum((GAM[i]*VG[:,i] for i in ax),s.zeros(4,1))
        a=simp(T*c)
        low=simp(VG*(ell-u))
        b=simp(VG*ell)
        vB=simp(tr(VG,B))
        flux=simp(a+low+vB*X/V)
        div=dot(ell,flux)
        for i in ax:
            dc=sum((GAM[j]*dVG[i][:,j]+conn(i)[j]*VG[:,j] for j in ax),s.zeros(4,1))
            da=-(dVG[i]*H+VG*h(i))*c+T*dc
            dl=dVG[i]*(ell-u)+VG*(dell[:,i]-Du[:,i])
            dv=tr(dVG[i],B)+tr(VG,DB[i])
            df=da+dl+(dv-2*u[i]*vB)*X/V+vB*DX[i]/V
            div+=df[i]+(GAM[i]*flux)[i]

        # Intrinsic 2D scalar curvature using derivatives in the affine frame W.
        dw=[simp(W.T*gam([h(i) for i in ax],W[:,a])*W) for a in pair]
        def ddw(a,b):
            return simp(W.T*sum((W[i,a]*W[j,b]*h(i,j) for i,j in product(ax,repeat=2)),s.zeros(4))*W)
        def gamma(a,b):
            return M([(dw[a][b,i]+dw[b][a,i]-dw[i][a,b])/2 for i in pair])
        sec=ddw(0,1)[0,1]-(ddw(0,0)[1,1]+ddw(1,1)[0,0])/2+dot(
            gamma(0,1),Mv*gamma(0,1))-dot(gamma(0,0),Mv*gamma(1,1))
        Rv=simp(2*Mv.det()*sec)
        # B_H in the frame of gradients, including its skew part.
        C=[[simp(P*((gam(DG,L[:,i])*F.T)[:,j]+gam(GAM,L[:,i])*L[:,j]))
             for j in pair] for i in pair]
        btest=sum((Mh[i,j]*C[i][j] for i,j in product(pair,repeat=2)),s.zeros(4,1))
        assert simp(btest-b).is_zero_matrix
        Bt=simp(sum(Mh[i,j]*Mh[k,l]*dot(C[i][k],H*C[l][j])
                    for i,j,k,l in product(pair,repeat=4)))
        skew=simp(dot(C[0][1]-C[1][0],H*(C[0][1]-C[1][0]))*Mh.det()/2)
        mx=simp(2*tr(VG*B,HG*B)/V)
        Z=simp(-T*M.hstack(*DX)*P)
        defect=simp(2*tr(VG*B,Z)/V)
        drift=simp(dot(ell-u,a)+dot(ell-u,X)*vB/V)
        rhs=Bt+dot(u,VG*u)-Rv+mx+defect+drift
        assert simp(div-rhs)==0,simp(div-rhs)
        if mix:
            assert skew>0 and Rv!=0 and defect!=0
        if not mix and not tilted:
            assert Rv==defect==Bt==skew==0
        print("  mixed",mix,"div, R_leaf, twist^2, commutator, drift",
              *[s.N(simp(t),6) for t in [div,Rv,skew,defect,drift]],flush=True)
if __name__=="__main__":
    run(test)
