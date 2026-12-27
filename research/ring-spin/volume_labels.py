"""Checks of the label functional and principal speeds on circular slabs."""
from weighted_yano import s, Q, M, simp, run, ax, dot

def verify(name,tilted,H,G,h,DG,GAM,conn,X,DX,V,u,Du,B,DB):
    # Foliation x,y constant. The new coordinate labels are obtained
    # by a positive determinant depending only on x,y.
    R=H[2:,2:]
    Ri=simp(R.inv())
    L=M([[1,0,0,0],[0,1,0,0]])
    HH=simp(L*G*L.T)
    Jlog=M([s.factor((HH.inv()*L*DG[i]*L.T).trace()/2) for i in ax])
    dS=M([s.factor((Ri*h(i)[2:,2:]).trace()/2) for i in ax])
    P=s.zeros(4)
    P[2:,:]=Ri*H[2:,:]
    QH=simp(s.eye(4)-P)
    # Gradient of log of the base relabelling determinant at the point.
    for c in (s.Integer(1),Q(1,1000)):
        dchange=u-Jlog-dS/c
        assert dchange[2:,:].is_zero_matrix
        gradD=simp(c*(Jlog+dchange-u))
        traceK=s.factor((Ri*B[2:,2:]).trace())
        mean=(sum((Ri[i,j]*GAM[i+2][:,j+2] for i in range(2) for j in range(2)),s.zeros(4,1)))
        assert simp(QH*(mean-G*gradD)).is_zero_matrix
        assert simp(traceK+dot(gradD,X))==0
        # total density and time-normalized action
        assert simp(H.det()*HH.det()-R.det())==0
    print("  changes of base area density, e^D sqrt(det G) = 1 OK")
    if not tilted:
        assert simp(QH*X).is_zero_matrix
        cr=simp(V/dot(X,H*X))
        assert Q(1,1000)<cr<1
        print("  characteristic threshold",s.N(cr,12))

def symbol():
    # Start with labels having normal metric diag(-1,1,1) at a point.
    p,t=s.symbols("p t")
    q=s.symbols("q:5")
    r=s.symbols("a:3")
    norm=s.diag(-1,1,1,1,1)
    D=s.eye(5)[:3,:]+t*M(r)*M(q).T
    J2=s.Poly(-(D*norm*D.T).det(method="domain-ge"),t)
    j1,j2=J2.nth(1),J2.nth(2)
    vert=q[3]**2+q[4]**2
    horiz=-q[0]**2+q[1]**2+q[2]**2
    assert s.expand(j1-2*dot(M(q[:3]),M(r)))==0
    assert s.expand(j2-j1**2/4-vert*(-r[0]**2+r[1]**2+r[2]**2))==0
    L=j2+(p-2)*j1**2/4 # second variation divided by p
    A=s.hessian(L,r)/2
    assert s.expand(A.det()+vert**2*(vert+(p-1)*horiz))==0
    print("label Hessian determinant OK")

if __name__=="__main__":
    symbol()
    run(verify)
