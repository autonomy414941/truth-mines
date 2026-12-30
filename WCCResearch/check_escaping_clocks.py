"""Sharp cases and failure tests for cone-volume through clock-cones.
These calculations test particular formulas. They do not prove the compactness results.
"""
from fractions import Fraction as F
from math import isclose
import mpmath as mp


def moving_light_cone():
    """Boost by rational stereographic speed. Sky integral divided by 4 pi."""
    count = 0
    for n in range(-31, 32):
        t = F(n, 32)
        beta = 2*t/(1+t*t)
        gamma = (1+t*t)/(1-t*t)
        assert gamma**2*(1-beta**2) == 1
        total, sky, energy = 0, 0, 0
        for k in range(-32, 32):
            a, b = F(k, 32), F(k+1, 32)
            E = lambda x: gamma*(1+beta*x)
            # Aberration sends a direction with past spatial cosine x to
            # (x + beta)/(1 + beta*x), derivative E**(-2).
            phi = lambda x: (x+beta)/(1+beta*x)
            assert phi(b)-phi(a) == (b-a)/(E(a)*E(b))
            sky += (phi(b)-phi(a))/2
            energy += (b-a)*(E(a)+E(b))/4
            for s in range(1, 4):
                ell = 1+gamma*F(s, 7)
                x = (a+b)/2
                e = E(x)
                alpha = ell**2
                lam = e*ell
                j = lam**2
                ds = 1/e
                dx_per_dsky = e*j
                dx_per_dn = e*alpha
                assert dx_per_dsky == dx_per_dn*e**2
                assert dx_per_dsky*ds**3/alpha == 1
                assert lam*j == ell*dx_per_dsky
                for h in (F(1, 7), F(1, 2), F(1)):
                    assert (h*lam)**3 == h**3*ell*dx_per_dsky
                count += 1
            total += (b-a)/2
        assert total == sky == 1 and energy == gamma
        # W = pi/3 (T_1^4 - T_0^4). The shell charge is 3W.
        L = F(13, 7)
        integral = sum(F(1, i+1)*a*gamma**(i+1)*L**(i+1)
                       for i, a in enumerate([1, 3, 3, 1]))
        assert 4*integral == (1+gamma*L)**4-1
        count += 1
    return count


def cone_deficit():
    """A focusing cone with sqrt(j) = t(1-c t), and the log identity."""
    count = 0
    for i in range(1, 41):
        c = F(i, 41)
        stop = min(F(1), 1/(2*c))
        j = (stop*(1-c*stop))**2
        I = lambda s: s**3/3-c*s**4/2+c**2*s**5/5
        assert 3*I(F(1)) >= 3*I(stop) >= j*stop
        assert stop**2 >= j and 9*I(F(1))**2 > j**3
        for n in range(1, 35):
            h = F(n, 35)
            assert 3*I(h) > h**3*(1-c)**2
            count += 1
    with mp.workdps(40):
        # A = diag(sin, sinh, t) has trace-free R = diag(1,-1,0).
        for z in (1, 2, 4, 6):
            b = 1-mp.exp(-z)
            for ell in (b, 2*b, 3*b):
                # Endpoint determinant is positive and strictly below flat.
                ratio = mp.sin(ell)*mp.sinh(ell)/(ell**2)
                assert 0 < ratio < 1
                def integrand(t):
                    if t < mp.mpf("1e-25"):
                        return 0
                    return (t*(1-t/ell)
                            *((mp.cot(t)-1/t)**2+(mp.coth(t)-1/t)**2))
                cost = mp.quad(integrand, [0, ell/2, ell])
                assert abs(cost + mp.log(ratio)) < mp.mpf("1e-30")
                count += 1
    return count


def timelike_cap():
    """Flat point cone, weight exponent 4 and tilted observer."""
    count = 0
    with mp.workdps(38):
        # On a flat time slice x = t tanh(r) n, nu=cosh(r),
        # alpha = (t/cosh(r))**3. Then nu dx/alpha = sinh(r)**2 dr dn.
        for r in range(1, 21):
            u = mp.mpf(r)/3
            for t in (mp.mpf("0.3"), mp.mpf(1), mp.mpf(17)):
                nu = mp.cosh(u)
                dx = (t*mp.tanh(u))**2*t/(nu**2)
                alpha = (t/nu)**3
                density = nu*dx/alpha
                assert abs(density/mp.sinh(u)**2-1) < mp.mpf("1e-34")
                count += 1
        for p in [3, 4, 5, 8, 10]:
            # v=tanh(r) gives C_p/(4 pi)=B(3/2,(p-2)/2)/2.
            coeff = mp.quad(lambda r: mp.sinh(r)**2/mp.cosh(r)**p, [0, 2, mp.inf])
            assert abs(2*coeff-mp.beta(mp.mpf(3)/2, mp.mpf(p-2)/2)) < mp.mpf("1e-30")
            count += 1
    for p in (3, 4, 7):
        for c in range(1, 9):
            for y in range(1, 13):
                for f in range(1, 8):
                    # Dual formula under c = c0**(p+1), v = y**(p+1).
                    lhs = F(c**(p+1), f**p)
                    rhs = (p+1)*c*y**p-p*f*y**(p+1)
                    assert lhs >= rhs and (lhs == rhs) == (c == f*y)
                    count += 1
    return count


def collapse_obstruction():
    """A quotient with k=1,2 violates the uniform r^4 bound.
    A positive point determinant alone does not imply index equality.
    """
    count = 0
    for k in (0, 1, 2, 3):
        previous = 0
        for i in range(1, 60):
            eps = F(1, 2**i)
            ratio = 4*eps**k/((k+1)*eps**3)
            assert ratio >= 1
            if i > 1:
                assert ratio/previous == 2**(3-k)
            assert (ratio == 1) == (k == 3)
            previous = ratio
            count += 1
    # Exact point-cone J(t)=diag(sin(r)/sin(ell),sinh(r)/sinh(ell),r/ell).
    with mp.workdps(40):
        for ell in (mp.mpf("0.05"), mp.mpf(1), mp.mpf("2.9"), mp.mpf("3.13")):
            alpha = mp.sin(ell)*mp.sinh(ell)*ell
            previous = 0
            for n in range(1, 42):
                r = ell*mp.mpf(2)**(-n)
                t = ell-r
                j = mp.sin(r)*mp.sinh(r)*r/alpha
                ratio = j/r**3
                assert ratio >= previous-mp.mpf("1e-34")
                assert ratio <= 1/alpha+mp.mpf("1e-34")
                previous = ratio
                for a in (mp.sin, mp.sinh, lambda x: x):
                    if n == 41:
                        assert isclose(float(a(t)*a(r)/(a(ell)*r)), 1, rel_tol=1e-9)
                count += 1
            assert abs(ratio*alpha-1) < mp.mpf("1e-33")
    return count


def test_fractional_volumes():
    count = 0
    for dim in (2, 3):
        for a in range(13):
            for b in range(13):
                for k in range(1, 19):
                    h = F(k, 19)
                    # On [0,1], positive concave root with positive value at 1.
                    # j(x)=x^dim * (b+1+a(1-x))^dim.
                    integral = 0
                    from math import comb
                    for i in range(dim+1):
                        c = comb(dim, i)*(a+b+1)**(dim-i)*(-a)**i
                        integral += c*h**(dim+i+1)/(dim+i+1)
                    assert (dim+1)*integral >= h**(dim+1)*(b+1)**dim
                    assert ((dim+1)*integral == h**(dim+1)*(b+1)**dim) == (a == 0)
                    count += 1
    return count


if __name__ == "__main__":
    counts = [f() for f in [moving_light_cone, cone_deficit, timelike_cap,
                            collapse_obstruction, test_fractional_volumes]]
    print("escaping clock cases:", counts, "total:", sum(counts))
