"""Cofactor tilt, quartic normalization, finite-volume Wick and exact threshold tests."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import factorial, gamma, pi, prod
import numpy as np
import sympy as S
from scipy.integrate import dblquad
from odd_kernel import D,pairs,Green,vface,curl


def cof(a):
    return np.stack([np.cross(a[:,i-2],a[:,i-1]) for i in range(3)],axis=1)


def gram(x):
    return np.stack([2*np.cross(x[:,i],x[:,j]) for i,j in pairs],axis=1)


def jacobians():
    rng = np.random.default_rng(982125)
    for _ in range(8):
        a,h = rng.normal(size=(3,3)),rng.normal(size=3)
        b = np.eye(3)+np.outer(h,h)/(np.sqrt(1+h@h)+1)
        z = a@b
        W = 2*cof(z)
        x = np.column_stack([a,a@h])
        f = gram(x)
        q = np.mean([8*np.linalg.det(x[:,t])**2 for t in combinations(D,3)])
        assert np.allclose(f@f.T,W@W.T)
        assert np.allclose(q,np.linalg.det(W)/4)
        jac = np.stack([(cof(z+m)-cof(z-m)).ravel()
                        for m in np.eye(9).reshape(9,3,3)])
        assert np.isclose(abs(np.linalg.det(jac)),1024*abs(np.linalg.det(z))**3)
        v,p = np.linalg.eigh(x@x.T)
        assert np.allclose(np.sort(np.linalg.eigvalsh(W@W.T)),
                           np.sort(4*np.prod(v)/v))
    # Verify cross-product orientation, including the cyclic order.
    m = np.eye(3)
    assert np.isclose(np.linalg.det(2*cof(m)),8)
    # The tilt by the determinant of W linearizes the density change.
    assert np.linalg.det(2*cof(-a))>0 and np.allclose(cof(-a),cof(a))
    print("cofactor Jacobian and four-minor orientation passed")


def singular_value_integral():
    # Direct ordered singular values (x,y,z)=(x,x u,x u w), u=a^2.
    def f(a,w):
        return w*(1-a*a)*(1-a*a*w)*(1-w)/(1+w+a*a*w)**4.5
    s = dblquad(f,0,1,lambda w:0,lambda w:1,epsabs=2e-13,epsrel=2e-13)[0]
    value = 64*gamma(4.5)*2**(-4.5)*s
    assert abs(value-np.sqrt(pi/8))<3e-13
    assert abs(gamma(5.5)/gamma(4.5)-4.5)<1e-13
    print("direct integral / proposed constant", value, np.sqrt(pi/8))


def wick():
    G,_ = Green(8)
    M = np.stack([curl(vface(G,*p)) for p in pairs])
    assert abs(np.trace(M[:,:,0,0,0,0])-3*(1-8**-4))<1e-14
    assert np.max(abs(np.trace(M,axis1=0,axis2=1)[1:]+3*8**-4))<1e-14
    # Cyclic directed columns use a sign on the last plane. Check the
    # Wick derivative 2 C_delta . partial_i Q by explicit cofactor summation.
    rng = np.random.default_rng(6724)
    C = gram(rng.normal(size=(3,4)))
    U = rng.normal(size=(6,6))
    tri = list(combinations(D,3))
    F = np.empty((4,3,3))
    signs = np.array([1,1,-1])
    def idx(t):
        a,b,c = t
        return [pairs.index(q) for q in [(a,b),(b,c),(a,c)]]
    for i,t in enumerate(tri):
        F[i] = C[:,idx(t)]*signs
    for i,t in enumerate(tri):
        six = np.zeros((3,6))
        six[:,idx(t)] = cof(F[i])*signs
        af = 0
        for flips in np.ndindex((2,)*4):
            sigma = np.array([(-1)**(flips[a]+flips[b]) for a,b in pairs])
            af += 2*np.sum((six*sigma)@U*(C*sigma))/16
        assert abs(af-2*np.linalg.det(F[i])*np.trace(U[np.ix_(idx(t),idx(t))]))<1e-11
    for t in range(8):
        tr = M[:,:,0,0,0,t].trace()
        x = np.mean([2*np.trace(M[:,:,0,0,0,t][np.ix_(idx(q),idx(q))]) for q in tri])
        assert abs(x-tr)<1e-14
        assert abs(3/8**4+x-3*int(t==0))<1e-14
    print("all separated bare scalar leading terms cancel")


def exact_threshold():
    # a = 2 cos(pi/8). The recursion for all 2 cos(j pi/8) lives in Q(a).
    t = S.symbols("t")
    K = S.QQ.alg_field_from_poly(S.Poly(t**4-4*t**2+2,t),"a")
    a = K.unit
    c = [K(2),a]
    for _ in range(7):
        c.append(a*c[-1]-c[-2])
    assert c[8]==K(-2)
    h = [K(2)-w for w in c]
    val = K.zero
    for indices in combinations_with_replacement(range(9),4):
        if not sum(indices) or 8 in indices:
            continue
        count = 24//prod(factorial(j) for j in Counter(indices).values())
        count *= prod(2 if i else 1 for i in indices)
        x = [h[i] for i in indices]
        s = sum(x)
        mask = prod((K(1)-z/K(4))**2 for z in x)
        face = sum((x[i]+x[j])*(K(4)-x[i])*(K(4)-x[j]) for i,j in pairs)
        time = sum(K(1)-2*z+z*z/K(2) for z in x)/K(4)
        val += count*mask*face*time/s
    result = K.to_sympy(val/K(16**4)+K(3)/K(8**4))
    assert result.is_Rational and S.Rational(14,100)<result<S.Rational(15,100)
    print("exact no-noise nearest neighbor, gamma_*",result,3/result,float(3/result))
    assert result-S.Rational(3,8)<0<result-S.Rational(3,32)

    # Direct unsymmetrized Fourier sum on the full grid, then add white curl.
    n = 16
    x = [4*np.sin(np.pi*np.arange(n).reshape(tuple(n if i==j else 1 for i in D))/n)**2
         for j in D]
    s = sum(x)
    s[(0,)*4] = np.inf
    v = prod((1-z/4)**2 for z in x)
    m = sum((x[i]+x[j])*(4-x[i])*(4-x[j]) for i,j in pairs)
    test = np.fft.ifftn(v*m/s).real[0,0,0,2]+3/8**4
    assert abs(test-float(result))<2e-14
    assert abs(sum((4*np.sin(np.pi*np.arange(8)/8)**2)
                   * np.cos(2*np.pi*np.arange(8)/8))/8+1)<1e-13


if __name__=="__main__":
    jacobians()
    singular_value_integral()
    wick()
    exact_threshold()
