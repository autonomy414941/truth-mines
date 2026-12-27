"""Independent invariant and error tests for infinity.tex. Python 3, SymPy, mpmath.

These finite checks exercise the transport signs, all ten real Weyl entries
and the map from physical transverse traceless data. They do not prove PDE
continuation, any asymptotic estimate or the Baire statement.
"""
from itertools import combinations, product
import sympy as sp


def check_reduction():
    """Solve the algebraic Weyl constraints without picking a polarization."""
    L, N = 0, 1
    I, screen = range(4), (2, 3)
    bivectors = list(combinations(I, 2))
    values = sp.symbols("d0:21")
    table = {}
    j = 0
    for i, ab in enumerate(bivectors):
        for cd in bivectors[i:]:
            table[ab, cd] = table[cd, ab] = values[j]
            j += 1

    def dab(a, b, c, d):
        if a == b or c == d:
            return sp.S.Zero
        return (-1)**((a > b)+(c > d))*table[tuple(sorted((a, b))), tuple(sorted((c, d)))]

    g = sp.Matrix([[0, -1, 0, 0], [-1, 0, 0, 0],
                   [0, 0, 1, 0], [0, 0, 0, 1]])
    eq = [sum(g[i, k]*dab(i, a, k, b) for i, k in product(I, repeat=2))
          for a, b in product(I, repeat=2)]
    eq += [dab(0, 1, 2, 3)+dab(1, 2, 0, 3)+dab(2, 0, 1, 3)]
    P = sp.Matrix([dab(N, L, N, L), dab(2, 3, N, L)]
                  + [dab(N, i, N, L) for i in screen]
                  + [dab(L, i, N, L) for i in screen]
                  + [dab(i, 2, i, a) for i in (L, N) for a in screen])
    A = sp.linear_eq_to_matrix(eq, values)[0]
    D = A.col_join(P.jacobian(values))
    assert A.rank() == 11 and D.rank() == 21
    coeff = sp.symbols("p h b0 b1 j0 j1 z0 z1 a0 a1")
    sol = next(iter(sp.linsolve((D, sp.zeros(len(eq), 1).col_join(sp.Matrix(coeff))), *values)))
    repl = dict(zip(values, sol))

    def d(a, b, c, e):
        return dab(a, b, c, e).xreplace(repl)


    half = sp.Rational(1, 2)
    # Angular physical connection at r=1 in Minkowski, ell=-k, g(ell,n)=-1.
    # Columns are the four frame derivatives.
    con = {}
    for a in screen:
        C = sp.zeros(4)
        C[a, L] = -1
        C[a, N] = half
        C[N, a], C[L, a] = -1, half
        assert C.T*g+g*C == sp.zeros(4)
        con[a] = C

    def cd(a, i, j, c, e):
        idx = (i, j, c, e)
        return sp.expand(-sum(con[a][p, v]*d(*idx[:t], p, *idx[t+1:])
                              for t, v in enumerate(idx) for p in I))

    def typ(*args):
        return 2+args.count(N)-args.count(L)

    rows = 0
    eps = {(2, 3): 1, (3, 2): -1}
    y = sp.symbols('y')
    for c, e in bivectors:
        # Compute the zeroth order term in all Maxwell equations from
        # actual physical frame slots, before rescaling or compactifying.
        for slot in (L, N):
            for k, l in bivectors:
                if slot == N and k == N and l in screen:
                    continue
                if slot == L and k == L and l in screen:
                    continue
                if (k, l) == (L, N):
                    if slot == N:
                        rhs = -sum(cd(a, N, a, c, e) for a in screen)
                    else:
                        rhs = sum(cd(a, L, a, c, e) for a in screen)
                elif (k, l) == (2, 3):
                    rhs = cd(2, slot, 3, c, e)-cd(3, slot, 2, c, e)
                else:
                    a = l
                    b = 5-a
                    rhs = ((1 if slot == N else -1)*cd(a, L, N, c, e)
                           - eps[a, b]*cd(b, 2, 3, c, e))*half
                i = typ(k, l, c, e)
                coef = (-(1+i)*half if slot == N else 5-i)
                assert sp.expand(rhs-coef*d(k, l, c, e)) == 0, (k, l, c, e, slot, rhs)
                if slot == N:
                    loss = i*half+(3-i*half)*y/2+coef*y
                    expected = i*half+(1-3*i*half/2)*y
                else:
                    loss = coef-(3-i*half)
                    expected = 2-i*half
                assert sp.simplify(loss-expected) == 0
                assert all(sp.S(expected).subs(y, val) >= 0 for val in [0, 1])
                rows += 1
    assert rows == 48
    print('Physical Bianchi reduction: all 48 split rows and both damping weights pass')


def check_input():
    # Derive the linearized variation using an exact Cartesian expression
    # for a trace-free, divergence-free axial l=2 field at the radial axis.
    # Given traceless symmetric H and n=x/r:
    # X=n cross grad_S(n.H.n) = 2 n cross Hn. T is its symmetrized derivative.
    # In homogeneous log mode u=r^b, K=r^(b-2)[-sym(nX)/2 - (b+1)T/4],
    # with nX here the sum of the two ordered tensors.
    x, y, z, b = sp.symbols('x y z b', real=True)
    coords = [x, y, z]
    r = sp.sqrt(x*x+y*y+z*z)
    n = sp.Matrix(coords)/r
    P = sp.eye(3)-n*n.T
    a, c, d, e, f = sp.symbols('a c d e f')
    H = sp.Matrix([[a, c, d], [c, e, f], [d, f, -a-e]])
    B = sp.Matrix([[0, -n[2], n[1]], [n[2], 0, -n[0]], [-n[1], n[0], 0]])
    X = 2*B*H*n
    T = P*(B*H-H*B)*P
    K = r**(b-2)*(-(n*X.T+X*n.T)/2-(b+1)*T/4)
    pole = {x: 0, y: 0, z: 1}
    jets = [K.diff(v).subs(pole).applyfunc(sp.expand) for v in coords]
    assert sp.expand(K.subs(pole).trace()) == 0
    assert all(sp.expand(sum(jets[j][i, j] for j in range(3))) == 0 for i in range(3))
    A = sp.Matrix(2, 2, lambda i, j: -2*jets[2][i, j]+jets[i][2, j]+jets[j][2, i])
    J = sp.Matrix([jets[2][i, 2]-jets[i][2, 2] for i in range(2)])
    T0 = T.subs(pole)[:2, :2]
    assert all(sp.expand(v) == 0 for v in A-(b*b-3)*T0/2)
    assert all(sp.expand(v) == 0 for v in J+b*X.subs(pole)[:2, :]/2)
    assert all(sp.expand(v) == 0 for v in 2*b*A-b*T0-b*(b*b-4)*T0)
    assert T0.reshape(4, 1).jacobian([a, c, d, e, f]).rank() == 2
    print('Cartesian TT data with five arbitrary coefficients and arbitrary exponent: pass')


def check_modes():
    # Solve the *unintegrated* two-component equations at l=2 by
    # RK4 in z, starting with actual TT data u=exp(i freq sigma).
    # Check at finite z and compare with the predicted 1/8 at the far end.
    import cmath
    maximum, remainder = 0., 0.
    for freq in [0, .25, 1, 2, -3, 5]:
        b = 1j*freq
        def rhs(z, a, j):
            y = cmath.exp(-z)
            return ((b*a+y*(j-a))/(1-y/2), -2*a-j)
        a, j = (b*b-3)/2, -b/2
        h = 1/1500.
        for n in range(18*1500):
            z = n*h
            u, v = rhs(z, a, j)
            if n % 500 == 0:
                q = u+2*a
                ref = (1/(2-cmath.exp(-z)))**3*(2*cmath.exp(z)-1)**b*b*(b*b-4)
                maximum = max(maximum, abs(q-ref)/(1+abs(ref)))
            u1, v1 = rhs(z+h/2, a+h*u/2, j+h*v/2)
            u2, v2 = rhs(z+h/2, a+h*u1/2, j+h*v1/2)
            u3, v3 = rhs(z+h, a+h*u2, j+h*v2)
            a += h*(u+2*u1+2*u2+u3)/6
            j += h*(v+2*v1+2*v2+v3)/6
        test = a/(2*cmath.exp(18)-1)**b
        rem = abs(test-b*(b-2)/8)
        remainder = max(remainder, rem)
    assert maximum < 3e-9 and remainder < 1e-6
    print('Six noncompact modes, maximum relative invariant residual %.4g, '
          'maximum absolute tail residual %.4g' % (maximum, remainder))


def check_top_rows():
    # Check the pde identity at arbitrary jets, not just on solutions.
    s, rho = sp.symbols('s rho', positive=True)
    Z = sp.Function('Z')(s, rho)
    j = sp.Function('j')(s, rho)
    N = lambda f: f.diff(s)-rho**2*f.diff(rho)/2
    # div(T)=-2 X and S(X)=T, so the coefficient of div Z is -2 Z.
    top = N(Z)-2*rho*Z+j
    next_row = j.diff(rho)-2*Z
    Q = -rho**3*Z.diff(rho)
    assert sp.expand(N(Q)-3*rho*Q/2+rho**3*(top.diff(rho)-next_row)) == 0
    # Re-express in s,r and check exact transport factor.
    r = sp.symbols('r', positive=True)
    v = 2*r-s
    profile = sp.Function('F')
    ans = (r/v)**3*profile(v)
    assert sp.simplify(ans.diff(s)+ans.diff(r)/2-3*ans/(2*r)) == 0
    print('Differentiated system and characteristic factor at arbitrary jets: pass')


def check_rank():
    # Choose a rational orthogonal frame for the screen. The smallest
    # eigenvalue equals that at t=1 by the triangular form of the map.
    Hs = [sp.diag(1, -1, 0)/sp.sqrt(2), sp.diag(1, 1, -2)/sp.sqrt(6)]
    for i, j in combinations(range(3), 2):
        H = sp.zeros(3)
        H[i, j] = H[j, i] = 1/sp.sqrt(2)
        Hs.append(H)
    for i, j in product(range(-5, 6), repeat=2):
        d = 1+i*i+j*j
        frame = sp.Matrix([[d-2*i*i, -2*i*j], [-2*i*j, d-2*j*j], [-2*i, -2*j]])/d
        assert frame.T*frame == sp.eye(2)
        a = [frame.T*H*frame for H in Hs]
        T = sp.Matrix([[-2*h[0, 1] for h in a], [h[0, 0]-h[1, 1] for h in a]])
        assert T*T.T == 2*sp.eye(2)
    t = sp.symbols('t')
    R = sp.Matrix([[1, t], [0, 1]])
    assert (R*R.T).det() == 1
    assert ((R*R.T).trace()).expand() == 2+t*t
    print('121 rational frames, uniform full angular rank and two time jets: pass')


if __name__ == '__main__':
    check_reduction()
    check_input()
    check_modes()
    check_top_rows()
    check_rank()
