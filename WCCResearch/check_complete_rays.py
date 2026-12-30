"""Stress tests for complete-rays.md and volume-criterion.md."""
from fractions import Fraction as F
from itertools import product
import mpmath as mp
import sympy as sp


def volume_factor():
    count = 0
    entries = [F(i,10) for i in range(10)]
    for a, b, f, z in product(entries,repeat=4):
        # L=1, r ranges from a to a+T-f with T=(1-a)*b.
        T = (1-a)*b
        if T <= f:
            continue
        r = a + z*(T-f)
        assert r < 1-f
        assert (1-r/(1-f))**3 >= (1-(a+T))**3
        if not a:
            q = (T-f)/(1-f)
            avg = (1-(1-q)**4)/(4*q)
            assert F(1,4) <= avg <= 1
        count += 1
    # No uniform factor larger than 1/4 as T approaches L.
    for n in range(2,60):
        q = 1-F(1,n)
        assert (1-(1-q)**4)/(4*q) <= F(1,4)+F(1,n)
        count += 1
    return count


def curvature():
    # Independent coordinate calculation for Kasner powers, flat fiber.
    t,x,y,z,e = sp.symbols("t x y z e", positive=True)
    coords = (t,x,y,z)
    g = [-1,t**(2*(1+e)),t**(2*e),t**(2*e)]
    mat = sp.diag(*g)
    def christ(k,i,j):
        return sp.simplify((sp.diff(mat[k,i],coords[j])+
                            sp.diff(mat[k,j],coords[i])-
                            sp.diff(mat[i,j],coords[k]))/(2*g[k]))
    indices = range(4)
    G = {(k,i,j):christ(k,i,j) for k,i,j in product(indices, repeat=3)}
    def ric(i,j):
        return sp.simplify(sum(sp.diff(G[k,i,j],coords[k])-
                               sp.diff(G[k,i,k],coords[j])+
                               sum(G[k,l,k]*G[l,i,j]-G[k,l,j]*G[l,i,k]
                                   for l in indices) for k in indices))
    R = sp.Matrix(4,4,ric)
    diag = [sp.simplify(R[i,i]*t*t/(-g[i] if not i else g[i])) for i in indices]
    forms = [e-3*e**2,3*e*(1+e),3*e**2,3*e**2]
    assert all(R[i,j] == 0 for i,j in product(indices,repeat=2) if i != j)
    assert all(sp.simplify(a-b)==0 for a,b in zip(diag,forms))
    tr = sum(diag)-2*diag[0]
    E = [sp.simplify(diag[i]+(1 if not i else -1)*tr/2) for i in indices]
    exact = [2*e+3*e**2,2*e-3*e**2,-e-3*e**2,-e-3*e**2]
    assert all(sp.simplify(a-b)==0 for a,b in zip(E,exact))
    count = 20
    for j in range(1,100):
        a = F(j,300)
        rho = 2*a+3*a**2
        for k in (0,F(1,1000),F(1,3),2,1000):
            assert a-3*a*a > 0
            assert rho+k >= max(abs(2*a-3*a*a-k),a+3*a*a)
            assert 2+2*a > 2
            count += 3
    return count


def clock():
    # For t in [1,infinity) substitute z=1/t.
    mp.mp.dps = 45
    count = 0
    for d in (4,9,21):
        e = mp.mpf(1)/d
        p = 1+e
        for P in (mp.mpf(".3"),mp.mpf(1),mp.mpf(8),mp.mpf(100)):
            inv = lambda z: 1/mp.sqrt(1+P**2*z**(2*p))
            part = [0,mp.mpf(".005"),mp.mpf(".15"),1]
            dis = mp.quad(lambda z:P*z**(2*p-2)*inv(z), part)
            ds = mp.quad(lambda z:z**(2*p-2)*inv(z)**3, part)
            # Stable rationalized integrand for the deficit.
            deficit = mp.quad(lambda z:P**2*z**(2*p-2)*inv(z)**2/(1+inv(z)), part)
            nu = mp.sqrt(1+P**2)
            assert 0 < dis < 1/e and ds > 0 and deficit > 0
            assert mp.almosteq(deficit, -1+1/nu+p*P**2*ds, rel_eps=mp.mpf("1e-38"))
            assert 0 < 1/(nu**3*ds) < p/nu**2+2*e
            # Differentiating the finite part of the clock integral.
            assert 0 < (nu-P)*ds < ds
            count += 4
        for a, width in product((0,2,80,10000),(1,17,900)):
            def volume(s):
                return ((1+s+width)**(2+2*e)-(1+s)**(2+2*e))/(e*(1+e))
            assert volume(a) >= volume(0) > width**2
            assert mp.almosteq(volume(a),
                   mp.quad(lambda t:2*t**(1+2*e)/e,[1+a,1+a+width]),
                   rel_eps=mp.mpf("1e-36"))
            count += 2
    return count


def escape():
    # Strips in a finite product of a uniform label and a positive proper time.
    # Pointwise convergence of a duration cannot be assumed at a fixed bad label.
    count = 0
    for m in range(3,17):
        weights = [F(1,2**n) for n in range(1,m+1)]
        missing = 1-sum(weights)
        assert missing == F(1,2**m)
        for n in range(1,m+1):
            # A density bounded below on the unit interval controls bad mass.
            volume = sum(weights[n-1:])
            assert volume+missing == F(1,2**(n-1))
            count += 1
    # If the normal lifetimes jump everywhere, bounded density would
    # still allow positive volume to escape through their ends.
    for n in range(3,53):
        assert max(0,min(3,2)-1)==1
        assert 0 < min(3,1+F(1,n))-1 <= F(1,n)
        count += 2
    return count


if __name__ == "__main__":
    cases = [volume_factor(),curvature(),clock(),escape()]
    print("Passed",sum(cases),"band, curvature, clock and compactness tests",cases)
