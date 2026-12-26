"""Exact arithmetic checks for KleinSeventh.md. No external data, needs SymPy."""
from itertools import product
from math import comb
import sympy as S

if not __debug__:
    raise RuntimeError("Run this file without -O")


def tangent_checks():
    x, y, z, a, b, t = S.symbols("x y z a b t")
    variables = (x, y, z)
    f = (a*x**4 + 7*b*x**3*z + 3*x**2*y**2 - 3*a**2*x**2*z**2
         - 6*b*x*y*z**2 - 5*a*b*x*z**3 + 2*y**3*z + 3*a*y**2*z**2
         + 2*a**2*y*z**3 - 4*b**2*z**4)
    J = a*x**2 + 3*b*x*z + 3*y**2 + 2*a*y*z
    d = S.cancel(2*(f-x**2*J)/z)
    assert S.expand((-2*J*z)*d-(2*J*x)**2+4*J*f) == 0
    Hessian = S.hessian(f, variables)
    H = S.expand(-Hessian.det()/54)
    grad = lambda h: S.Matrix([S.diff(h, v) for v in variables])
    M = Hessian.row_join(grad(H)).col_join(S.Matrix([[*grad(H), 0]]))
    U = -16807*b**3-63798*b**2*t**3+168108*b*t**6+37048*t**9
    V = (823543*b**5+33647614*b**4*t**3-6473096*b**3*t**6
         -122088400*b**2*t**9-261479248*b*t**12+489993056*t**15)
    def at(point, expect):
        sub = dict(zip(variables, point))
        sub[a] = -3*t**2
        assert S.expand(f.subs(sub)) == 0
        A = M.subs(sub)
        c4 = A.det()/9
        # Jacobi's determinant differentiation formula before evaluation.
        dc4 = S.Matrix([S.trace(A.adjugate()*M.diff(v).subs(sub))/9
                        for v in variables])
        c6 = S.Matrix.hstack(grad(f).subs(sub), grad(H).subs(sub), dc4).det()/14
        obs = (d.subs(sub), H.subs(sub), c4, c6)
        assert all(S.expand(h-k) == 0 for h, k in zip(obs, expect))
        return S.cancel(-27*c4/obs[0]**2), S.cancel(-54*c6/obs[0]**3)
    a0, b0 = at((0,1,0), (4,4,2304*t**2,-55296*b))
    assert S.expand(a0+3*t**2*6**4) == S.expand(b0-b*6**6) == 0
    W = b+2*t**3
    T = 226*t**3-49*b
    a1, b1 = at((1,t,0), (8*W,-T*W,-144*t*W**2*U,432*W**3*V))
    da, db = S.expand(a1*S.Rational(2,3)**4), S.expand(b1*S.Rational(2,3)**6)
    assert S.expand(da-12*t*U) == S.expand(db+4*V) == 0
    fac = T**7*(2*t**3-b)*W**2
    assert S.expand(V**2+16*t**3*U**3-fac) == 0
    assert S.expand(4*da**3+27*db**2-432*fac) == 0
    assert S.expand(1728*4*da**3-432*27648*t**3*U**3) == 0
    assert S.expand(U.subs(b,S.Rational(226,49)*t**3)+S.Rational(107495424,49)*t**9) == 0
    example = {t:S.I,b:3}
    aa, bb = (S.expand(g.subs(example)) for g in (da, db))
    assert aa == -7334760-11497356*S.I
    assert bb == 1638172812+17256981560*S.I
    assert S.expand_complex(S.Abs(T.subs(example))**2) == 5*14537
    for root in (2,3):
        r = lambda g: int(S.expand(g.subs(example)).subs(S.I,root))%5
        assert (r(T)==0) == (root==3)
        assert r(W)*r(2*t**3-b)*r(da) != 0
    for g in [W, 2*t**3-b,T,db]:
        u, v = g.subs(example).as_real_imag()
        assert (u**2+v**2)%7 != 0
    for prime, a0, b0, trace in [(5,-1,1,-2),(29,3,3,4)]:
        assert -sum(S.legendre_symbol(j**3+a0*j+b0,prime) for j in range(prime)) == trace
        for q in (3,7):
            assert S.legendre_symbol(trace**2-4*prime,q) == -1
    for q, a0, b0 in [(23,-1,1),(13,3,3)]:
        disc = -16*(4*a0**3+27*b0**2)
        assert disc%q==0 and disc%(q*q)!=0 and (48*a0)%q!=0
    nchecks = 0
    for p in S.primerange(5,360):
        if p%4!=1 or p in (5,13):
            continue
        for root in S.sqrt_mod(-1,p,all_roots=True):
            left,right=(int(x.subs(S.I,root)) for x in (aa,bb))
            def trace(a,b):
                return -sum(S.legendre_symbol(x**3+a*x+b,p) for x in range(p))
            if (4*left**3+27*right**2)%p:
                assert (trace(left,right)-trace(3,3))%7 == 0
                nchecks += 1
    assert nchecks==64
    print("Mod-7 Frobenius congruences checked at 64 split Gaussian primes.")
    print("Quartic, derivatives, models, factored discriminant and Gaussian checks passed.")


def symmetric_matrix(g, m):
    a,b,c,d=g
    row = [0]*(m+1)**2
    for i in range(m+1):
        for j in range(m-i+1):
            for h in range(i+1):
                row[i*(m+1)+j+h] += (comb(m-i,j)*comb(i,h)*a**(m-i-j)*
                                     b**(i-h)*c**j*d**h)
    return [z%7 for z in row]


def finite_checks():
    matrices=list(product(range(7), repeat=4))
    det=lambda g:(g[0]*g[3]-g[1]*g[2])%7
    tr=lambda g:(g[0]+g[3])%7
    group = [g for g in matrices if det(g)==1]
    assert len(group)==336
    for m in (1,5):
        pivots={}
        for g in group:
            if (tr(g)**2-4)%7==0:
                continue
            row=symmetric_matrix(g,m)
            for j in sorted(pivots):
                row=[(a-row[j]*b)%7 for a,b in zip(row,pivots[j])]
            if any(row):
                j=next(i for i,e in enumerate(row) if e)
                pivots[j]=[x*pow(row[j],-1,7)%7 for x in row]
        assert len(pivots)==(m+1)**2
        print("Semisimple span dimension in Sym^%d is %d."%(m,len(pivots)))
    vertices={g for g in group if tr(g)==2 and g!=(1,0,0,1)}
    seen={(1,1,0,1)}
    while True:
        old=len(seen)
        seen.update({v for v in vertices if any((g[3]*v[0]-g[1]*v[2]-
                     g[2]*v[1]+g[0]*v[3])%7==5 for g in seen)})
        if len(seen)==old:
            break
    assert seen==vertices and len(vertices)==48
    # For r = ratio of eigenvalues, r+r^-1 = trace^2/determinant - 2.
    for g in matrices:
        if det(g) not in (1,6):
            continue
        h=(tr(g)**2*pow(det(g),-1,7)-2)%7
        z=[2,h]
        for _ in range(4):
            z.append((h*z[-1]-z[-2])%7)
        assert (2*det(g))%7 in z[1:]
    print("All 48 noncentral trace-two vertices connected. Both determinant obstructions passed.")


if __name__=="__main__":
    tangent_checks()
    finite_checks()
