"""Independent checks for sky.tex (Python 3, SymPy and mpmath).

Use pure algebra, exact sphere differentiation and an error-scale computation.
No script here proves the characteristic or the continuation theorem.
"""

from itertools import combinations, product
import sympy as sp
import mpmath as mp


def check_weyl_and_flux():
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

    p, h, b0, b1, j0, j1, z0, z1, a0, a1 = coeff
    C, Cp = (sp.Matrix([[u, v], [v, -u]])
             for u, v in [sp.symbols("c0 c1"), sp.symbols("cp0 cp1")])
    V = sp.symbols("v0 v1")
    B, J = (b0, b1), (j0, j1)
    eps = sp.Matrix([[0, 1], [-1, 0]])
    for ai, a in enumerate(screen):
        for bi, b in enumerate(screen):
            assert d(a, N, b, L) == (-int(a == b)*p+eps[ai, bi]*h)/2
            for ci, c in enumerate(screen):
                assert d(b, N, c, a) == -int(b == c)*B[ai]+int(b == a)*B[ci]
                assert d(c, a, L, b) == -int(b == c)*J[ai]+int(b == a)*J[ci]

    # Orthonormal angular frame at the observation. Each Gamma is a 4x4
    # matrix whose column i represents the derivative of the i-th vector.
    Gam = {i: sp.zeros(4) for i in I}
    sch = sp.zeros(4)
    sch[N, L] = sch[L, N] = sp.Rational(1, 2)
    for ai, a in enumerate(screen):
        sch[L, a] = sch[a, L] = V[ai]/2
        for bi, b in enumerate(screen):
            Gam[a][b, L] = Gam[a][N, b] = C[ai, bi]/2
            sch[a, b] = (int(a == b)+Cp[ai, bi])/2
    assert all(M.T*g+g*M == sp.zeros(4) for M in Gam.values())

    def conn(tensor, deriv, *idx):
        return sp.expand(-sum(Gam[deriv][k, i]*tensor(*idx[:r], k, *idx[r+1:])
                              for r, i in enumerate(idx) for k in I))

    def div_conn(b, c, e):
        return sp.expand(sum(g[i, k]*conn(d, i, k, b, c, e)
                             for i, k in product(I, repeat=2)))

    assert div_conn(N, N, L) == C[0, 0]*a0+C[0, 1]*a1
    for ai, a in enumerate(screen):
        assert div_conn(N, L, a) == -sum(C[ai, bi]*B[bi] for bi in range(2))
    hc = conn(lambda i, j: sch[i, j], 2, 3, L)-conn(lambda i, j: sch[i, j], 3, 2, L)
    assert sp.expand(hc+(C*Cp-Cp*C)[0, 1]/4) == 0
    for a, b in product(screen, repeat=2):
        ab = div_conn(a, L, b)
        assert not (ab.free_symbols & set(coeff[2:]))

    # All last spectator slots included. Test both flux kernels and
    # the dimension of their intersection on the algebraic subspaces.
    ps = sp.symbols('p0:10')
    pm = sp.zeros(4)
    for t, (i, j) in enumerate((i, j) for i in I for j in range(i, 4)):
        pm[i, j] = pm[j, i] = ps[t]
    trow = sp.Matrix([(g*pm).trace()]).jacobian(ps)
    fluxes = []
    for side in (L, N):
        Fs = [(side, 2), (side, 3), (L, N), (2, 3)]
        wd = sp.Matrix([d(a, b, i, j) for a, b in Fs for i, j in bivectors]).jacobian(coeff)
        pd = trow.col_join(sp.Matrix([pm[a, i] for a in (side, 2, 3) for i in I]).jacobian(ps))
        assert wd.rank() == 8 and pd.rank() == 9
        fluxes.append((wd, pd))
    assert all(a.col_join(b).rank() == 10 for a, b in zip(*fluxes))
    print('Weyl rank 10, boundary contractions, flux kernels of sizes 2 + 1: pass')


def check_maxwell():
    # Directly assemble divergence and triple-index curl on arbitrary
    # partial derivatives in a flat null frame.
    L, N, X, Y = range(4)
    I, S = range(4), (X, Y)
    slots = ((L, X), (L, Y), (N, X), (N, Y), (L, N), (X, Y))
    D = sp.Matrix(4, 6, sp.symbols("DF0:24"))

    def deriv(a, b, c):
        if b == c:
            return 0
        return D[a, slots.index((b, c))] if (b, c) in slots else -D[a, slots.index((c, b))]

    div = [-deriv(N, L, i)-deriv(L, N, i)+sum(deriv(j, j, i) for j in S)
           for i in I]
    curl = lambda i, j, k: deriv(i, j, k)+deriv(j, k, i)+deriv(k, i, j)
    rows = ([-div[i]-curl(L, N, i) for i in S]+[-div[i]+curl(L, N, i) for i in S]
            + [div[L]-div[N], curl(L, X, Y)+curl(N, X, Y)])
    M = [sp.Matrix(rows).jacobian(D[i, :]) for i in I]
    assert all(A == A.T for A in M)
    assert M[N] == sp.diag(2, 2, 0, 0, 1, 1)
    assert M[L] == sp.diag(0, 0, 2, 2, 1, 1)
    assert [rows[i].coeff(D[j, 5]) for i in range(4) for j in S] == [0, 1, -1, 0]*2
    print('Maxwell principal rows, signs and both constant fluxes: pass')


def check_sphere():
    z, phi = sp.symbols('z phi', real=True)
    h = 1-z*z
    q = sp.diag(1/h, h)
    qi = q.inv()
    coords = [z, phi]
    I = range(2)

    def d(i, c):
        return sp.diff(c, coords[i])

    def G(k, i, j):
        return sp.cancel((d(i, q[k, j])+d(j, q[i, k])-d(k, q[i, j]))*qi[k, k]/2)

    def der(v, i, j):
        return sp.cancel(d(i, v[j])-sum(G(k, i, j)*v[k] for k in I))

    def dd(t, a, i, j):
        return sp.cancel(d(a, t[i, j])-sum(G(k, a, i)*t[k, j]+G(k, a, j)*t[i, k]
                                          for k in I))

    def tracefree(v):
        grad = sp.Matrix(2, 2, lambda i, j: der(v, i, j))
        return ((grad+grad.T-q*(qi*grad).trace())/2).applyfunc(sp.cancel)

    def div(t):
        return sp.Matrix([sp.cancel(sum(qi[i, i]*dd(t, i, i, j) for i in I))
                          for j in I])

    # Physical real parts include non-axisymmetric fields. Complex arithmetic
    # is only a convenience for the angular derivative.
    for mode in (0, 1, 2):
        f = [3*z*z-1, z*sp.sqrt(h), h][mode]*sp.exp(sp.I*mode*phi)
        v = sp.Matrix([d(i, f) for i in I])
        for sign in (1, -1):
            if sign == -1:
                v = sp.Matrix([[0, -1], [1, 0]])*qi*v
            T = tracefree(v)
            w = div(T)
            assert all(sp.simplify(t) == 0 for t in w+2*v)
            H = sp.Matrix(2, 2, lambda i, j: d(i, w[j])-d(j, w[i]))
            f1 = sp.cancel(sum(qi[i, i]*der(w, i, i) for i in I))
            P = tracefree(sp.Matrix([d(i, f1) for i in I])-div(H))/4
            assert all(sp.simplify(t) == 0 for t in P-3*sign*T)
    for ell in range(2, 9):
        v = sp.Matrix([sp.diff(sp.legendre(ell, z), z), 0])
        T = tracefree(v)
        assert tracefree(div(T)) == -sp.Rational((ell-1)*(ell+2), 2)*T
    print('Sphere harmonic projections, both parities, m=0,1,2 and zonal l=2..8: pass')


def check_kerr():
    s, r, z, p = X = sp.symbols('s rho z p')
    mass, spin = sp.symbols('M J')
    h = 1-z*z
    # Only the displayed mass and spin orders of the rescaled Kerr metric
    # are needed. Compute Riemann directly and subtract the Schouten trace.
    g = sp.Matrix([[-r*r+2*mass*r**3, -1, 0, 2*spin*r**3*h],
                   [-1, 0, 0, 0], [0, 0, 1/h, 0], [2*spin*r**3*h, 0, 0, h]])
    gi, I = g.inv(), range(4)
    from functools import lru_cache

    @lru_cache(None)
    def G(i, j, k):
        return sp.cancel(sum(gi[i, a]*(g[k, a].diff(X[j])+g[j, a].diff(X[k])
                                       -g[j, k].diff(X[a])) for a in I)/2)

    @lru_cache(None)
    def rup(i, c, a, b):
        return G(i, b, c).diff(X[a])-G(i, a, c).diff(X[b])+sum(
            G(j, b, c)*G(i, a, j)-G(j, a, c)*G(i, b, j) for j in I)

    ric = sp.Matrix(4, 4, lambda c, b: sp.cancel(sum(rup(a, c, a, b) for a in I)))
    P = (ric-(gi*ric).trace()*g/6)/2

    def curvature(a, b, c, e):
        W = sum(g[i, e]*rup(i, c, a, b) for i in I)-(
            g[a, e]*P[b, c]-g[b, e]*P[a, c]-g[a, c]*P[b, e]+g[b, c]*P[a, e])
        assert sp.simplify(W.subs(r, 0)) == 0
        return sp.factor(W.diff(r).subs(r, 0))

    assert curvature(0, 1, 0, 1) == 2*mass
    assert curvature(1, 2, 0, 1) == 0
    assert sp.expand(curvature(1, 3, 0, 1)+3*spin*h) == 0
    print('Rescaled outgoing Kerr, p=2M and j_phi=-3J sin^2(theta): pass')


def check_balance():
    # A rational compact test profile suffices for the moment checks.
    z = sp.symbols('z')
    w = (1-z*z)**5
    rate = sp.diff(w, z)**2
    norm = sp.integrate(rate, (z, -1, 1))
    for i in range(5):
        c = 1+sp.Rational(2*i+1, 20)
        d = sp.Rational(1, 25)
        assert c-d > 1 and c+d < sp.Rational(3, 2)
        m = sp.integrate(((c+d*z)+(3-c-d*z))*rate, (z, -1, 1))/(2*norm)
        assert m == sp.Rational(3, 2)
    basis = [sp.diag(1, -1, 0)/sp.sqrt(2), sp.diag(1, 1, -2)/sp.sqrt(6)]
    for i, j in combinations(range(3), 2):
        B = sp.zeros(3)
        B[i, j] = B[j, i] = 1/sp.sqrt(2)
        basis.append(B)
    for i, j in product(range(-5, 6), range(-4, 5)):
        n = sp.Matrix([2*i, 2*j, 1-i*i-j*j])/(1+i*i+j*j)
        P = sp.eye(3)-n*n.T
        T = [P*A*P-(P*A).trace()*P/2 for A in basis]
        assert sum((A*A).trace() for A in T) == 2
    # Nonresonant exact factor in the log-periodic profile
    k = sp.symbols('k', positive=True)
    assert sp.simplify(sp.diff(k**(2+sp.I)/((1+sp.I)*(2+sp.I)), k, 2)-k**sp.I) == 0
    print('Five symmetric derivative-energy moments and 99 rational frame tests: pass')


def komar_audit():
    # Separate normalization audit for the null-lapse convention in the notes.
    mp.mp.dps = 45
    a = mp.mpf(4)/5
    for r in [mp.mpf(8)/5, mp.mpf(2)/5, mp.mpf(3), mp.mpf(7)]:
        def calc(z, mode):
            S = r*r+a*a*z*z
            D = r*r-2*r+a*a
            B = (r*r+a*a)**2-a*a*D*(1-z*z)
            Bp = 4*r*(r*r+a*a)-2*a*a*(r-1)*(1-z*z)
            G = B*(1-z*z)/S
            # zeta = g(nabla_phi L,N/a_opt), g(L,N/a_opt)=-1.
            zeta = -mp.sqrt(B)*G*a*(B-r*Bp)/(S*B*B)
            return (zeta if mode == 0 else zeta**2/G)*mp.sqrt(B)
        J = mp.quad(lambda z: calc(z, 0), [-1, 0, 1])/4
        Q = 8*mp.pi*mp.quad(lambda z: calc(z, 1), [-1, 0, 1])
        assert abs(J-a) < mp.mpf('1e-37')
        print('Komar r=%s: J=%s, 4 int zeta_phi^2/G - 4pi = %s' %
              tuple(mp.nstr(x, 10) for x in (r, J, Q-4*mp.pi)))


if __name__ == '__main__':
    check_weyl_and_flux()
    check_maxwell()
    check_sphere()
    check_kerr()
    check_balance()
    komar_audit()
