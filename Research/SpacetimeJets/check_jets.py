"""Algebra and stress tests for jets.tex.

The numerical tests concern the reference angular characteristic map.
They do not certify existence, gluing, category or the infinite induction.
Requires Python 3, NumPy, SciPy and SymPy.
"""
import math
import random

import numpy as np
from scipy.integrate import solve_ivp
import sympy as sp


def kerr():
    # Ingoing Kerr with v,r,theta,phi and q=sin(theta)^2.
    r, a, q = sp.symbols("r a q", positive=True)
    A = r**2+a*a
    S = A-a*a*q
    D = A-2*r
    g = sp.Matrix([
        [-1+2*r/S, 1, 0, -2*r*a*q/S],
        [1, 0, 0, -a*q],
        [0, 0, S, 0],
        [-2*r*a*q/S, -a*q, 0, q*(A+2*r*a*a*q/S)]])
    gi = g.inv().applyfunc(sp.factor)
    dx = sp.Matrix([1, -1, 0, 0])
    dy = sp.Matrix([-1, 2*A/D-1, 0, 0])
    dr = sp.Matrix([0, 1, 0, 0])
    for dt in (dx, dy):
        assert sp.factor((dt.T*gi*dt)[0]+1+2*r/S) == 0
        assert sp.factor((dt.T*gi*dr)[0]-2*r/S) == 0
    assert sp.factor((dr.T*gi*dr)[0]-D/S) == 0
    assert sp.factor(dy[1]+dx[1]-4*r/D) == 0
    C = sp.eye(4)
    C[0, 1] = 2*A/D
    C[3, 1] = 2*a/D
    go = (C.T*g*C).applyfunc(sp.factor)
    assert go[1, 0] == -1 and go[1, 1] == 0 and go[1, 3] == a*q
    assert sp.factor(go.extract([2, 3], [2, 3]).det()-q*(A*A-a*a*D*q)) == 0
    assert sp.factor(g.det()+S**2*q) == 0
    print("ingoing, outgoing, chart transition, cut determinant")

    fr, ft, Q, P = sp.symbols("Fr Ft Q P")
    dv = sp.Matrix([1, fr, ft, 0])
    assert sp.factor(S*(dv.T*gi*dv)[0]-2*A*fr-D*fr**2-ft**2-a**2*q) == 0
    assert sp.factor(S*(dr.T*gi*dv)[0]-A-D*fr) == 0
    root = -Q/(A+P)
    assert sp.factor((2*A*root+D*root**2+Q)*(A+P)**2-Q*(P*P-A*A+D*Q)) == 0
    assert sp.factor((A+D*root-P)*(A+P) + P**2-A**2+D*Q) == 0
    m = sp.symbols("m", positive=True)
    rp, rm = 2-m, m
    rate = (rp-rm)/(4*rm)
    assert sp.simplify((4*rm/(rm-rp))*rate+1) == 0
    print("Hamilton-Jacobi root, ray speed, inner clock logarithm")


def angular():
    # sigma=|a|/r+, in particular test both ends of the spin range.
    lowest, total = 1.0, 0
    for sig in (0.003, .01, .05, .2, .5, .76, .92, .995, .99999):
        ap = 2*sig/(1+sig*sig)
        rp, rm = 2/(1+sig*sig), 2*sig*sig/(1+sig*sig)
        b = np.linspace(0., math.pi/2, 43)
        Q = (ap*np.sin(b))**2
        # Integrate the Mino angle, beta derivative, polar and Jacobi equations
        # directly using lambda=arctan(|a|/r) as independent variable.
        def rhs(lam, u):
            theta, dtheta, J, dJ, z, zbeta = np.split(u, 6)
            si, co = math.sin(lam), math.cos(lam)
            d = (1-2*si*co/ap)*(si/ap)**2  # Delta/A^2
            fac = (1-d*Q)**(-.5)
            slope = fac**3*d*ap**2*np.sin(b)*np.cos(b)
            return np.concatenate((fac*dtheta, -fac*np.sin(theta)*np.cos(theta),
                                  fac*dJ, -fac*np.cos(2*theta)*J, fac, slope))
        u0 = np.concatenate((b, 0*b, 1+0*b, 0*b, 0*b, 0*b))
        span = math.atan2(ap, rm)
        sol = solve_ivp(rhs, [0., span], u0, method="DOP853", rtol=3e-11,
                        atol=2e-13, t_eval=np.linspace(0., span, 90))
        assert sol.success and abs(rp*rm-ap*ap) < 2e-15
        th, vel, J, dJ, z, zb = np.split(sol.y, 6)
        f = J+vel*zb
        assert np.all(np.diff(th, axis=0) > 0)
        assert np.all(f >= (1-2/math.pi)*sig-sig**3/6-1e-8)
        assert np.all(z <= math.pi/2-2*math.atan(sig)+sig+1e-8)
        assert np.all(zb <= sig**3/6+1e-8)
        assert np.all(J >= np.cos(z)-1e-8)
        lowest = min(lowest, f.min())
        total += th.size
    print(f"{total} angular samples, smallest polar Jacobian {lowest:.8f}")


def simple_rank(B, modulus):
    A = B.copy() % modulus
    rank = 0
    for j in range(A.shape[1]):
        rows = np.flatnonzero(A[rank:, j])
        if not len(rows):
            continue
        ix = rank+int(rows[0])
        if ix != rank:
            A[[ix, rank]] = A[[rank, ix]]
        row = A[rank, j:].copy()*pow(int(A[rank, j]), -1, modulus) % modulus
        A[rank+1:, j:] = (A[rank+1:, j:]-A[rank+1:, j:j+1]*row) % modulus
        rank += 1
        if rank == len(A):
            break
    return rank


def packets():
    """Lower bounds on exact real ranks with rational null directions.
    Compute spatial derivatives only of electric and magnetic Weyl tensors.
    The two arrays have 5 components each at order zero. All points lie
    in a small cone obtained by stereographic coordinates x,y in (0,.01).
    """
    mod = 65521
    rng = random.Random(4728)
    cols, dirs = [], []
    for _ in range(193):
        x, y = rng.randrange(1, 1000), rng.randrange(1, 1000)
        z = 100000
        D = x*x+y*y+z*z
        if D % mod == 0:
            continue
        inv = pow(D, -1, mod)
        X = np.array([2*x*z, 2*y*z, z*z-x*x-y*y], dtype=np.int64)*inv % mod
        U = np.array([z*z-x*x+y*y, -2*x*y, -2*x*z], dtype=np.int64)*inv % mod
        V = np.array([-2*x*y, z*z-y*y+x*x, -2*y*z], dtype=np.int64)*inv % mod
        T = np.column_stack((X, U, V))
        assert np.all((T.T@T) % mod == np.eye(3, dtype=np.int64))
        E = np.outer(U, U)-np.outer(V, V)
        H = np.outer(U, V)+np.outer(V, U)
        select = ([0, 1, 0, 0, 1], [0, 1, 1, 2, 2])
        for polarization in (E, H):
            field = polarization % mod
            assert field.trace() % mod == 0 and np.all((field@X) % mod == 0)
            dual = np.cross(X, field.T).T % mod
            assert (dual-dual.T).max() == 0 and dual.trace() % mod == 0
            cols.append(np.concatenate((field[select], dual[select])))
            dirs.append(X)
    H, X = np.array(cols).T, np.array(dirs).T
    assert H.shape[1] > 330
    basis = [np.ones_like(X)]
    for _ in range(10):
        basis.append((basis[-1]*X) % mod)
    result = []
    for j in range(11):
        mon = np.array([basis[a][0]*basis[b][1]*basis[j-a-b][2] % mod
                        for a in range(j+1) for b in range(j-a+1)])
        data = (H[:, None, :]*mon[None, :, :]).reshape(-1, H.shape[1]) % mod
        r = simple_rank(data, mod)
        m = j+2
        dim = 6*(m+1)**2-4*math.comb(m, 2)-4*math.comb(m+3, 2)
        assert r == dim == 2*(j+1)*(j+5)
        assert simple_rank(data[:, ::2], mod) <= min(len(cols)//2, r)
        assert simple_rank(data[:, :2], mod) == 2
        result.append(r)
    print("jet ranks in a narrow cone, orders 0 to 10:", result)


def null_tests():
    """Test rank eight at a null direction, using an opposite plane wave.
    Same-direction control is intentionally rank zero.
    """
    direction = sp.Matrix([1, 0, 0, 1])
    for sign in (-1, 1):
        k = sp.Matrix([-1, 0, 0, sign])
        q = k.dot(direction)
        E1, E2 = sp.diag(0, 1, -1, 0), sp.zeros(4, 4)
        E2[1, 2] = E2[2, 1] = 1
        blocks = []
        for j in range(4):
            block = sp.zeros(2)
            for l, E in enumerate((E1, E2)):
                for i, b in enumerate((1, 2)):
                    r = sum(direction[u]*direction[v]*(
                        k[1]*k[v]*E[u, b] + k[u]*k[b]*E[1, v]
                        - k[u]*k[v]*E[1, b] - k[1]*k[b]*E[u, v])/2
                        for u in range(4) for v in range(4))
                    block[i, l] = q**j*r
            blocks.append(block)
        assert sp.diag(*blocks).rank() == (8 if sign == -1 else 0)
    print("null contraction ranks 8 and 0 for opposite and parallel incidence")


def separating():
    # Integral lifts of distinct real null lines, with projective action.
    rng = random.Random(1002)
    def line():
        x, y = rng.randrange(-60, 60), rng.randrange(-60, 60)
        return sp.Matrix([-(1+x*x+y*y), 2*x, 2*y, 1-x*x-y*y])

    def factor(lines, p):
        for h in sp.Matrix.hstack(*lines).T.nullspace():
            if h.dot(p):
                return h
        raise AssertionError("bad separating hyperplane")

    def evalpoly(forms, p):
        return math.prod(h.dot(p) for h in forms)

    def derivative(forms, p, w):
        return sum(h.dot(w)*evalpoly(forms[:j]+forms[j+1:], p)
                   for j, h in enumerate(forms))

    metric = sp.diag(-1, 1, 1, 1)
    boost = sp.Matrix([[5, 4, 0, 0], [4, 5, 0, 0], [0, 0, 3, 0], [0, 0, 0, 3]])/3
    rotation = sp.Matrix([[1, 0, 0, 0], [0, 0, -1, 0],
                          [0, 1, 0, 0], [0, 0, 0, 1]])
    reflection = sp.diag(1, -1, 1, 1)
    for A in (boost, rotation, reflection, -boost):
        assert A.T*metric*A == metric
        rays = [line() for _ in range(9)]
        pair = rays+[A.T*x for x in rays]
        assert all(p.dot(metric*p) == 0 for p in pair)
        for i in range(9):
            rest = pair[:i]+pair[i+1:]
            forms = [factor(rest[j:j+2], pair[i]) for j in range(0, len(rest), 2)]
            assert len(forms) == 9 and evalpoly(forms, pair[i]) != 0
            assert all(evalpoly(forms, p) == 0 for p in rest)
    for U in (boost, rotation, boost*rotation):
        A = U-U.inv()
        assert A.T*metric + metric*A == sp.zeros(4)
        rays = [line() for _ in range(10)]
        for i, p in enumerate(rays):
            rest = rays[:i]+rays[i+1:]
            forms = [factor(rest[j:j+3], p) for j in (0, 3, 6)]
            product = forms*2+[factor([p], A.T*p)]+forms[:2]
            assert len(product) == 9 and evalpoly(product, p) == 0
            assert derivative(product, p, A.T*p) != 0
            for q in rest:
                assert evalpoly(product, q) == derivative(product, q, A.T*q) == 0
    print("36 discrete frame and 30 infinitesimal frame separators")


if __name__ == "__main__":
    kerr()
    angular()
    packets()
    null_tests()
    separating()
    print("all checks passed")
