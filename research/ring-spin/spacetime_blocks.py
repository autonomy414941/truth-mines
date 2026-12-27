"""Exact Clifford block check in signature (-,+,+,+,+)."""
from spin_bilinear import s, Matrix, g, ch, eye, zeros, I, expand


def scalar_check():
    a,b,h=s.symbols('a b h')
    c,d,e=s.symbols('c d e')
    T=Matrix([[a,b],[h,-a]])
    W=Matrix([[c,d],[e,-c]])
    K=T*W-W*T
    gram=Matrix([[-(A*B).trace()/2 for B in (T,W)] for A in (T,W)])
    assert expand(K.det()-4*gram.det())==0
    M=Matrix(2,2,s.symbols('m0:4'))
    u=Matrix(s.symbols('u0:2'))
    v=Matrix(s.symbols('v0:2'))
    assert expand(u.row_join(M*v).det()-(M.adjugate()*u).row_join(v).det())==0
    print('traceless Gram and adjugate identities checked')


def block_check():
    J=g[0]*g[1]
    P=Matrix.hstack(*(J-I*eye(4)).nullspace())
    basis=P.row_join(g[0]*P)
    R=basis.inv()
    assert R*J*basis==s.diag(I,I,-I,-I)
    rho=[]
    for A in (ch,g[2],g[3]):
        M=R*A*basis
        r=M[:2,:2]
        assert r.trace()==0 and M==s.diag(r,-r)
        rho.append(r)
    assert Matrix.hstack(*(A.reshape(4,1) for A in rho)).rank()==3

    y=Matrix(2,3,s.symbols('y0:6'))
    z=Matrix(s.symbols('z0:2'))
    c=s.symbols('c')
    M=[]
    S=zeros(4)
    for i in (0,1):
        m=sum((y[i,j]*r for j,r in enumerate(rho)),zeros(2))-4*c*z[i]*eye(2)
        M.append(m)
        D=sum((y[i,j]*r for j,r in enumerate((ch,g[2],g[3]))),zeros(4))
        S+=g[i]*(D+4*c*z[i]*eye(4))
    direct=R*S*basis
    assert direct[:2,:2]==direct[2:,2:]==zeros(2)
    assert (direct[:2,2:]-M[0]-I*M[1]).applyfunc(expand)==zeros(2)
    assert (direct[2:,:2]+(M[0]-I*M[1]).adjugate()).applyfunc(expand)==zeros(2)
    print('space-time block pencil checked')
    r=Matrix(s.symbols('w0:3'))
    U=sum((r[j]*G for j,G in enumerate(rho)),zeros(2))
    bilinear=s.diag(-1,1,1)
    assert (U**2+r.dot(bilinear*r)*eye(2)).applyfunc(expand)==zeros(2)
    assert all(expand((G*(eye(2)+U)).trace()/2+(bilinear*r)[j])==0
               for j,G in enumerate(rho))
    print('normalization and Lorentzian sign checked')


if __name__=='__main__':
    scalar_check()
    block_check()
