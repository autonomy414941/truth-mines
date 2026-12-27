"""Check the Lorentzian projected spin curvature and its leading brackets."""
from spin_bilinear import s, Matrix, g, ch, eye, zeros, I, expand
from sympy import cancel, Rational as Q

eta=s.diag(-1,1,1,1,1)
generators=[ch]+g
E=[eye(5)[:,i] for i in range(5)]


def simp(M):
    return M.applyfunc(cancel)


def cliff(v):
    return sum((v[i]*generators[i] for i in range(5)),zeros(4))


def wedge(v,w):
    return (v*w.T-w*v.T)*eta


def lift(M):
    T=M*eta
    return -sum((T[i,j]*generators[i]*generators[j]
                 for i in range(5) for j in range(5)),zeros(4))/4


def comm(M,N):
    return M*N-N*M


def direct(W):
    assert (W.T*eta*W)[0]==-1
    S=(eye(4)-cliff(W))/2
    P=eye(5)+W*W.T*eta
    assert simp(S*S-S)==zeros(4) and S.trace()==2
    for v in E:
        assert simp(S*cliff(v)*S-(v.T*eta*W)[0]*S)==zeros(4)
    for v in E:
        for w in E:
            X=P*v
            Y=P*w
            R=wedge(v,w)
            # Spinor Gauss formula. The commutator term is that of
            # the derivatives of S, with dW represented here by 2X,Y.
            C=lift(P*R*P-2*wedge(X,Y))
            actual=S*(lift(R)+comm(cliff(X),cliff(Y))/2)*S
            assert simp(actual-C*S)==zeros(4)
            assert simp(comm(C,S))==zeros(4)
            A=cliff(W)*cliff(X)/2
            assert simp(comm(A,cliff(W))+cliff(X))==zeros(4)
            assert simp((A-cliff(X)/2)*S)==zeros(4)
            # Also use a curvature generator independent of X,Y.
            R=wedge(E[0],E[3])+2*wedge(E[2],E[4])
            assert simp(S*lift(R)*S-lift(P*R*P)*S)==zeros(4)
    print('screen projector checked for',list(W))


def asymptotic():
    # Three Euclidean spatial vectors and one orthogonal angular vector.
    a,b=s.symbols('a b',nonzero=True)
    c,d=s.symbols('c d')
    # H = I - 2 n n^T, n=(3/5,4/5), up to the common curvature sign.
    n=Matrix([Q(3,5),Q(4,5)])
    H=eye(2)-2*n*n.T
    p,q=(H[0,i]*E[1]+H[1,i]*E[2] for i in range(2))
    K=comm(wedge(p,E[4]),wedge(q,E[4]))
    assert lift(K).det()==Q(1,16)
    # v = projected transverse derivative. Complex bilinear length matters.
    v=c*E[3]+d*E[4]
    K=comm(wedge(v,a*E[1]),wedge(v,b*E[2]))
    assert expand(16*lift(K).det()-(a*b*(c*c+d*d))**4)==0
    print('two projected curvature limits checked')


if __name__=='__main__':
    direct(E[0])
    direct(I*E[3])
    direct(Q(5,3)*E[0]+Q(4,3)*E[4])
    direct(Q(3,5)*I*E[3]+Q(4,5)*I*E[4])
    asymptotic()
