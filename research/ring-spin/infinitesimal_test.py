"""Exact obstruction for horizontal angular loops on sample stationary metrics.

A common line for all short zero-shift angular rectangles and their
translates would be annihilated by [K,[A1,K]], K=[A1,A2]. Compute its
Dirac determinant over the rational/quadratic data, avoiding spin frames.
"""
from ring_metric import s, x, y, l, n, g as ring
from sympy import Matrix, Rational as Q, sqrt, cancel


def simplify(M):
    return M.applyfunc(cancel)


def spherical():
    sigma = y+4-3*x
    delta = (y+4)*(y+1)-10*y
    p = Matrix([1,0,0,2*x,1-x])
    return s.diag(-1,sigma/(4*x*(1-x)),sigma/(4*delta),(y+4)*x,
                  (y+1)*(1-x))+10/sigma*p*p.T


def angular(g, point, cylinder=False):
    def at(M):
        return simplify(M.subs(point))
    G = at(g)
    dG = [at(g.diff(t)) for t in (x,y)] + [s.zeros(5)]*2
    f, beta = -G[0,0], G[1:,0]
    b = 2/(1+f**2)
    H = simplify(G[1:,1:]+(2*b-f*b*b)*beta*beta.T)
    if cylinder:
        H = simplify((1-f)*G[1:,1:]-beta*beta.T)
    assert H.is_positive_definite
    derivs = []
    for D in dG:
        df, dbeta = -D[0,0], D[1:,0]
        db = -4*f*df/(1+f**2)**2
        if cylinder:
            derivs.append(simplify((1-f)*D[1:,1:]-df*G[1:,1:]-dbeta*beta.T-beta*dbeta.T))
            continue
        derivs.append(simplify(D[1:,1:]+(2*db-df*b*b-2*f*b*db)*beta*beta.T+
                                   (2*b-f*b*b)*(dbeta*beta.T+beta*dbeta.T)))
    # i_T star dT-flat, with time and two base variables before angles.
    dxi = s.zeros(5)
    for i in (0,1):
        for j in range(5):
            dxi[i+1,j] += dG[i][j,0]
            dxi[j,i+1] -= dG[i][j,0]
    inv = simplify(G.inv())
    raised = simplify(inv*dxi*inv)
    vol = sqrt(cancel(-G.det()))
    omega = s.zeros(4)
    for i in range(4):
        for j in range(i+1,4):
            a,bb = [k for k in range(4) if k not in (i,j)]
            omega[i,j] = cancel((-1)**(i+j-1)*vol*raised[a+1,bb+1])
            omega[j,i] = -omega[i,j]
    J = s.diag(simplify(H.inv()),1)

    def operator(k,c):
        M = s.zeros(5)
        for i in range(4):
            for j in range(4):
                M[i,j] = (derivs[j][i,k]-derivs[i][k,j])/2
            M[i,4] = 2*c*omega[k,i]
            M[4,i] = -M[i,4]
        return simplify(J*M)
    tFm = s.zeros(4)
    for i,D in enumerate(dG[:2]):
        dB = 4*f*D[0,0]/(1+f**2)**2
        for a in (2,3):
            tFm[i,a] = D[a+1,0] if cylinder else -b*D[a+1,0]-dB*beta[a]
            tFm[a,i] = -tFm[i,a]
    Z = Matrix([[omega[a,i], tFm[a,i], derivs[i][a,2], derivs[i][a,3]]
                for i in (0,1) for a in (2,3)])
    angular_diff = Matrix([[derivs[i][a,k] for i in (0,1)]
                           for a in (2,3) for k in (2,3)])
    return operator, f, simplify(Z), angular_diff


def bracket(A,B):
    return simplify(A*B-B*A)


def obstruction(operator,c):
    A,B = [operator(k,c) for k in [2,3]]
    K = bracket(A,B)
    W = bracket(K,bracket(A,K))
    S = simplify(W*W)
    return cancel(((S*S).trace()-S.trace()**2/4)/16)


def cases():
    yield 'MP',spherical(),{x:Q(9,20),y:128}
    for name,lam,nu in [('ER',Q(1,2),0), ('PS',Q(13,18),Q(1,9)),
                         ('PSext',Q(2,3),Q(1,9))]:
        yield name,ring.subs({l:lam,n:nu}),{x:-Q(193,200), y:-Q(203,200)}


if __name__ == "__main__":
    for name,g,point in cases():
        for cyl in (False,True):
            op,f,Z,Y = angular(g,point,cyl)
            detZ = cancel(Z.det())
            assert detZ != 0 and detZ.is_zero is False
            rank = Y.rank()
            assert rank==2
            K = bracket(op(2,0),op(3,0))
            S = simplify(K*K)
            detK = cancel(((S*S).trace()-S.trace()**2/4)/16)
            assert detK.is_Rational and detK>0 and f>0
            print(name,'cylinder' if cyl else 'regular',
                  'det Z',detZ.evalf(10),'rank',rank,'det spin K',detK.evalf(10))
            for c in (0,Q(1,4)):
                D = obstruction(op,c)
                assert D.is_Rational and D>0, D
                print('   coupling',c,'det spin [K,[A1,K]]',D.evalf(10),flush=True)
