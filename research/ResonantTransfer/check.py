"""Exact checks for the two-input vacuum calculation. Requires SymPy."""
from functools import cache
from itertools import product
from math import comb

from sympy import (I, Matrix, Rational as Rat, diag, diff, eye, factor, simplify,
                   sqrt, symbols, zeros)


def eq(lhs, rhs, name):
    d = lhs - rhs
    if hasattr(d, "rows"):
        defect = d.applyfunc(simplify)
        if defect == zeros(d.rows, d.cols):
            return
    else:
        defect = simplify(d)
        if defect == 0:
            return
    raise AssertionError(f"{name} defect {defect}")


def kasner():
    w, m, x, y = symbols("w m x y", positive=True)  # w=1+s
    h = Matrix([[1, 2, 0, 0], [2, 4-w**-2, 0, 0],
                [0, 0, w**4, 0], [0, 0, 0, w**4]])
    inv = h.inv()
    def dot(M):
        return M.diff(w)/w**2
    k = Matrix([0, m, x, y])
    eq((k.T*inv*k)[0], (x*x+y*y-w**6*m*m)/w**4, "radicand")
    eq(inv[0, 0], 1-4*w*w, "temporal t")
    K = dot(h)/2
    H = (inv*K).trace()
    eq(dot(K)+H*K-2*K*inv*K, zeros(4), "tangential vacuum")
    eq(-diff(H, w)/w**2-(inv*K*inv*K).trace(), 0, "normal vacuum")
    eq(H**2-(inv*K*inv*K).trace(), 0, "scalar constraint")
    print("Kasner equations, constraint, temporal sign formula and angular symbol passed")


def projection():
    # Check both signs and a turning point for the non-diagonal chart at s=0.
    h = Matrix([[1, 2, 0, 0], [2, 3, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    inv = h.inv()
    for k in [Matrix([0, 1, 1, 1]), Matrix([0, 5, 0, 1]),
              Matrix([0, 5, 3, 4])]:
        p = (k.T*inv*k)[0]
        def action(H):
            J = H*inv*k
            return p*H+(inv*H).trace()*k*k.T-k*J.T-J*k.T
        for i in range(4):
            for j in range(i+1):
                H = eye(4)[:, i]*eye(4)[:, j].T
                H += H.T
                eq(action(action(H)), p*action(H), "minimal polynomial")
                if p > 0:
                    z = eye(4)-k*k.T*inv/p
                    block = z*H*z.T
                    eq(action(H)/p, block+(inv*block).trace()*k*k.T/p, "projection")
    print("Normal evolution minimal polynomial on elliptic, oscillatory and null modes passed")


# Covector frame (dr,L,L',N,T), L.L'=1. Metric equals its own inverse.
G = eye(5)
G[1, 1] = G[2, 2] = 0
G[1, 2] = G[2, 1] = 1
dr, L, Lp, N, T = (eye(5)[:, i] for i in range(5))


def sym(a, b):
    return a*b.T+b*a.T


def waves(m, a):
    P = a*dr+I*(m*L+a*N)
    w = m*N-a*Lp+m*m*L/(2*a)
    z = -L/a
    E = [w*w.T, sym(w, T), T*T.T-sym(w, z)/2, sym(T, z), z*z.T]
    for A in E:
        eq(A*G*P, zeros(5, 1), "transverse")
        eq((G*A).trace(), 0, "trace")
    return P, E


def mixed(P, Q, A, B):
    # Direct coefficient of x*y in Ric(g + x A exp(P) + y B exp(Q)).
    # No use of a Killing field or a null symbol simplification.
    @cache
    def gamma(label, i, j):
        p, H = (P, A) if label == 0 else (Q, B)
        return G*(p[i]*H[:, j]+p[j]*H[:, i]-H[i, j]*p)/2
    @cache
    def cross(i, j):
        return -G*(A*gamma(1, i, j)+B*gamma(0, i, j))
    @cache
    def gmat(label, i):
        return Matrix.hstack(*(gamma(label, i, j) for j in range(5)))
    tr = [Matrix([gmat(t, i).trace() for i in range(5)]) for t in range(2)]
    tr2 = [sum(cross(i, j)[j] for j in range(5)) for i in range(5)]
    def entry(i, j):
        val = (P+Q).dot(cross(i, j))-(P+Q)[j]*tr2[i]
        for t in range(2):
            val += tr[t].dot(gamma(1-t, i, j))-(gmat(t, j)*gmat(1-t, i)).trace()
        return val.expand()
    return Matrix(5, 5, entry)


def mixed_test():
    cases = [(8, 1, -7, 1), (3, 2, -3, 4), (4, 7, 8, 14)]
    for m, a, n, b in cases:
        P, E = waves(m, a)
        Q, F = waves(n, b)
        for i, j in product(range(5), repeat=2):
            R = mixed(P, Q, E[i], F[j])
            eq(R, R.T, "mixed symmetry")
            actual = (L.T*G*R*G*L)[0]/(a+b)**2
            expected = -Rat((m*b-n*a)**2, 2) if i == j == 0 else 0
            eq(actual, expected, f"mixed principal term {m,a,n,b,i,j}")
            wave_sum = P+Q
            eq(R*G*wave_sum, (G*R).trace()*wave_sum/2, "mixed Bianchi")
            if m*b == n*a:
                eq(R, R[0, 0]*(dr+I*(m*L/a+N))*(dr+I*(m*L/a+N)).T,
                   "parallel nonlinear source")
    print("75 independent full mixed Ricci tests, all physical slots and Bianchi passed")


def rates():
    v, x, y, m, n = symbols("v x y m n", real=True)
    x, y = symbols("x y", positive=True)
    q = lambda a, b: sqrt(a*a-v*b*b)
    eq(diff(q(x+y, m+n)-q(x, m)-q(y, n), v).subs(v, 0),
       (m*y-n*x)**2/(2*x*y*(x+y)), "separation derivative")
    eq((x*y-v*m*n)**2-(x*x-v*m*m)*(y*y-v*n*n), v*(x*n-y*m)**2, "tilted rate")
    u = 301
    mass = u*u-1
    b = u*u+1
    d = Rat(8*u*u, mass**2)
    eq(b*b-mass**2, 4*u*u, "rational resonance")
    eq((13*u)**2-3*d*mass**2/2, 157*u*u, "final gap")
    if not (0 < d < Rat(1, 10000) and
            157 > (8*Rat(11, 10)*(1+2*d))**2*2):
        raise AssertionError("integral estimate")
    for i, j in product(range(7), range(8)):
        if (i, j) not in [(0, 0), (6, 7)] and 13*abs(8*i-7*j) <= i+j:
            raise AssertionError("record sublabel")
    for n in (1, 2, 3, 10, 100, 1000):
        i, j = 6+7*n, 7+8*n
        if 8*i-7*j != -1:
            raise AssertionError("Bezout family")
    print("Saddle Hessian, both comparison rates and exact order-13 bounds passed")


@cache
def trees(i, j):
    # Number and sign of ordered binary interaction histories at this vertex.
    if i+j == 1:
        return 1, 0
    positive = negative = 0
    for a, b in product(range(i+1), range(j+1)):
        if a*j == b*i:
            continue
        p, q = trees(a, b)
        r, s = trees(i-a, j-b)
        # A nonparallel vertex changes sign exactly once.
        positive += p*s+q*r
        negative += p*r+q*s
    return positive, negative


def tree_test():
    for i, j in product(range(1, 10), repeat=2):
        p, q = trees(i, j)
        if (i+j) % 2 == 0 and not (p == 0 and q > 0):
            raise AssertionError("even sign")
        if (i+j) % 2 == 1 and not (p > 0 and q == 0):
            raise AssertionError("odd sign")
        # Upper bound by all ordered full binary trees with prescribed leaf counts.
        if p+q > comb(2*(i+j-1), i+j-1)//(i+j)*comb(i+j, i):
            raise AssertionError("tree count")
    p, q = trees(6, 7)
    print(f"Order 13 has {p} positive and {q} negative nonparallel ordered histories")


if __name__ == "__main__":
    kasner()
    projection()
    mixed_test()
    rates()
    tree_test()
