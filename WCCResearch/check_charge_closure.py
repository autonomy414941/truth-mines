"""Symbolic sign, normalization and borderline scaling checks for charge-closure.md.

Uses exact SymPy arithmetic. No check below establishes the analytic compactness,
the existence or smoothness of gluing, or future null completeness.
"""
from itertools import product

import sympy as s

IX = range(3)
pairs = list(product(IX, repeat=2))
triples = list(product(IX, repeat=3))
S = (s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]),
     s.Matrix([[1, 0], [0, -1]]))
Id = s.eye(2)
Z = s.zeros(2)


def verify(ok, msg):
    if not ok:
        raise AssertionError(msg)


def eq(A, B, msg):
    diff = A-B
    for entry in diff if isinstance(diff, s.MatrixBase) else [diff]:
        if s.factor(s.expand(entry)) != 0:
            raise AssertionError((msg, entry))


def spinor_flux():
    for a, b in pairs:
        eq(S[a]*S[b]+S[b]*S[a], 2*int(a == b)*Id, 'Clifford sign')

    def dh(i, a, b):
        return s.Symbol(f'd{i}{min(a,b)}{max(a,b)}', real=True)

    om = [sum(((dh(b, i, a) - dh(a, i, b))*S[a]*S[b]/8
               for a, b in pairs), Z) for i in IX]
    for i in IX:
        eq(om[i]+om[i].H, Z, 'spin connection is skew')
        for b in IX:
            frame = sum(((dh(b, i, a)-dh(a, i, b))*S[a]/2 for a in IX), Z)
            eq(om[i]*S[b]-S[b]*om[i], frame, 'spin compatibility')
    for a in IX:
        m = om[a]-sum((S[a]*S[i]*om[i] for i in IX), Z)
        flux = sum(dh(i, i, a)-dh(a, i, i) for i in IX)
        eq((m+m.H)/2, flux*Id/4, 'physical energy flux divided by four')
        verify(s.expand((m+m.H)[0, 0]) != 0, 'nontrivial energy test')

    k = s.Matrix(3, 3, lambda i, j: s.Symbol(f'k{min(i,j)}{max(i,j)}', real=True))
    t = s.trace(k)
    B = [sum((k[i, j]*S[j]/2 for j in IX), Z) for i in IX]
    eq(sum((S[i]*B[i] for i in IX), Z), t*Id/2, 'Dirac zeroth-order term')
    eq(sum((b.H*b for b in B), Z)-t**2*Id/4,
       (s.trace(k.T*k)-t**2)*Id/4, 'Hamiltonian constraint')
    for i in IX:
        eq(2*B[i]-t*S[i], sum(((k[i, j]-int(i == j)*t)*S[j] for j in IX), Z),
           'momentum constraint flux sign')
    E, px, py, pz, lam = s.symbols('E Px Py Pz lam', real=True)
    mat = E*Id+px*S[0]+py*S[1]+pz*S[2]
    eq((mat-lam*Id).det(), (E-lam)**2-px**2-py**2-pz**2, 'cone eigenvalues')
    verify((Id+2*S[1]).det() < 0, 'positive time need not imply positive spin matrix')
    verify((Id-S[0]).rank() == 1, 'nonzero null jump allows one zero eigenvalue')
    print('PASS  Pauli conventions, frame connection, both fluxes and Lorentz order')


def bowen_york():
    X = s.Matrix(s.symbols('x y z', real=True))
    P = s.Matrix(s.symbols('P1:4', real=True))
    r = s.sqrt(X.dot(X))
    n = X/r
    B = 3*(P*n.T+n*P.T-(s.eye(3)-n*n.T)*P.dot(n))/(2*r**2)
    eq(s.trace(B), 0, 'Bowen-York trace')
    for i in IX:
        eq(sum(B[i, j].diff(X[j]) for j in IX), 0, 'Bowen-York divergence')
    eq(B*n*r**2, (P+n*n.T*P)*3/2, 'sphere integrand')
    # The area average of n n^T is I/3.
    eq(4*s.pi*(P+s.eye(3)*P/3)*3/2, 8*s.pi*P, 'linear momentum units')
    E = s.Symbol('E', real=True)
    h = 2*E*s.eye(3)/r
    Eflux = sum(n[i]*(h[i,j].diff(X[j])-h[j,j].diff(X[i])) for i,j in pairs)
    eq(Eflux*r**2*4*s.pi, 16*s.pi*E, 'energy units')
    print('PASS  trace, divergence and both ADM units of the intermediate end')


def costs():
    L, N, tau = s.symbols('L N tau', positive=True)
    jump = 1/(N*L)
    eq((s.sqrt(jump)*s.sqrt(L))**2*N, 1, 'half-weight budget')
    eq((s.sqrt(jump)*L**(s.Rational(1,2)+tau))**2*N, L**(2*tau),
       'supercritical failure')
    eq(s.integrate(L**(-1-2*tau), (L, 1, s.oo)), 1/(2*tau),
       'integrable exterior remainder')
    v = s.Symbol('v', positive=True)
    eq(s.integrate(1/L, (L, 1, v)), s.log(v), 'borderline logarithm')
    for n in range(2, 41):
        r0 = n**3
        # First moments divided by a length-step charge. The upper bound
        # log r <= sqrt(r) is valid on [1, infinity).
        for i in (0, n//2, n-1):
            r = s.Integer(r0)*128**i
            verify(n*(1+s.sqrt(r))/r <= 2/s.sqrt(n), 'uniform moment ratios')
        q = s.Matrix([1, 1-s.Rational(1, n), 0, 0])
        verify(0 < q[0]**2-q[1]**2 < s.Rational(2,n), 'null limit')
    print('PASS  half-weight square budget, stronger weights, radial integrals and null limit')


if __name__ == '__main__':
    spinor_flux()
    bowen_york()
    costs()
    print('Algebraic checks passed. These checks do not cover existence or evolution.')
