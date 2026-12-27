"""Reproducible checks for extreme.tex. Use Python 3, SymPy, SciPy and NumPy.
These test the reasoning and normalizations. They do not verify existence,
regularity, or the cited characteristic input.
"""
import itertools as it
import sympy as s
import numpy as np
from scipy.integrate import solve_ivp


def zeros(A):
    for e in A:
        assert s.cancel(e) == 0, s.factor(e)


def kerr():
    # Unit M. Use x = cos(theta); column order v, r, x, phi.
    r, x = s.symbols("r x", real=True)
    Q, A, D, H = r**2 + x**2, r**2 + 1, (r - 1)**2, 1 - x**2
    g = s.Matrix([[-1+2*r/Q, 1, 0, -2*r*H/Q],
                  [1, 0, 0, -H],
                  [0, 0, Q/H, 0],
                  [-2*r*H/Q, -H, 0, H*(A+2*r*H/Q)]])
    inv = s.Matrix([[H, A, 0, 1], [A, D, 0, 1],
                    [0, 0, H, 0], [1, 1, 0, 1/H]]) / Q
    zeros(inv*g - s.eye(4))
    zeros([g.det() + Q**2])
    P = s.eye(4)
    P[0, 1], P[3, 1] = 2*A/D, 2/D
    S = s.diag(1, -1, 1, 1)
    zeros(P.T*g*P - S*g*S)
    dt = s.Matrix([1, -1, 0, 0])
    dto = s.Matrix([1, 1 - 2*A/D, 0, 0])
    for d in (dt, dto):
        zeros([(d.T*inv*d)[0]+1+2*r/Q])
    K = g*s.Matrix([1, 0, 0, s.Rational(1, 2)])
    k1 = K.subs({r: 1})
    zeros(k1 - s.Matrix([0, (1+x**2)/2, 0, 0]))
    zeros([s.diff(K[0] + K[3]/2, r).subs(r, 1)])
    omega = s.cancel(-s.diff(K[3], r).subs(r, 1)/(2*k1[1]))
    zeros([omega + 2*s.diff(x/(1+x**2), x)])
    assert 4*s.integrate(omega, (x, -1, 1)) == -8
    kd = s.cancel(-s.diff(g[3, 3].subs(r, 1), x, 2)/8)
    zeros([kd - 2*(1-3*x**2)/(1+x**2)**3])
    print("Kerr inverse, both temporal covectors, outgoing chart, horizon flux and Gaussian curvature verified")


def weyl():
    # All algebraic curvature variations in a null basis (k, e1, e2, N)
    # with vanishing first tangent pair. Impose trace by linear algebra.
    i4 = range(4)
    pairs = [(a, 3) for a in range(3)]
    t = s.symbols("a:6")
    W = s.Matrix([[t[0], t[1], t[2]], [t[1], t[3], t[4]], [t[2], t[4], t[5]]])
    H = s.Matrix([[0, 0, 0, -1], [0, 1, 0, 0], [0, 0, 1, 0], [-1, 0, 0, 0]])

    def Z(a, b, c, d):
        if (min(a,b), max(a,b)) not in pairs or (min(c,d), max(c,d)) not in pairs:
            return 0
        return (1 if (a<b)==(c<d) else -1)*W[min(a,b), min(c,d)]

    eqs = [sum(H[i,j]*Z(i,a,j,b) for i,j in it.product(i4, repeat=2))
           for a,b in it.product(i4, repeat=2)]
    sol = list(s.linsolve(eqs, t))[0]
    assert sol[:3] == (0,0,0) and sol[3]+sol[5] == 0
    assert len(set().union(*(a.free_symbols for a in sol))) == 2
    for a,b,c,d in it.product(i4, repeat=4):
        assert Z(a,b,c,d)+Z(b,c,a,d)+Z(c,a,b,d) == 0
    print("tangential integrability and Ricci traces leave just the two incoming shear components")


def symdiv():
    # Surviving defect must be antisymmetric in the two divergence slots.
    a = s.symbols("u:9")
    def b(k,i,j):
        return (0 if i==j else (1 if i<j else -1)*a[3*k+3-i-j])
    def w(k,i,j):
        return (b(k,i,j)+b(i,j,k)-b(j,k,i))/s.Integer(2)
    for k,i,j in it.product(range(3), repeat=3):
        zeros([w(k,i,j)+w(i,k,j), w(k,i,j)-w(k,j,i)-b(k,i,j)])
    print("symmetrization of the supported momentum inverse verified for all 27 slots")


def ray(theta0, R, r):
    u0, u1 = 1/R, 1/r
    B = np.sin(theta0)**2
    def rhs(u, z):
        th, q, _, _, j, qj, _, _ = z
        A, D = 1+u*u, u*u*(1-u)**2
        speed = np.sqrt(A*A-D*B)
        P = B*u*u/(A+speed)
        return np.array([q, -np.cos(th)*np.sin(th), -1+P,
                         -np.sin(th)**2+A*B/(A+speed), qj,
                         -np.cos(2*th)*j, 1, D/(2*speed**2)])/speed
    result = solve_ivp(rhs, (u0,u1), [theta0,0,0,0,1,0,0,0], method="DOP853",
                       rtol=2e-12, atol=1e-13)
    assert result.success
    th, q, phi, v, j, _, length, db = result.y[:,-1]
    assert abs(q**2 + np.sin(th)**2 - B) < 1e-9
    if 0 <= theta0 <= np.pi:
        assert -1e-12 <= th <= np.pi + 1e-12
    assert length <= u1+1e-12 and abs(v) <= length+1e-11
    assert db < 1/12 and j >= np.cos(length)-1e-10
    dj = j+q*db*np.sin(2*theta0)
    assert dj > 1/36
    return th, dj, phi, v


def sweep():
    n, low = 0, 10
    for th,R,r in it.product(np.linspace(0,np.pi,17), (3,20,1e6), (.75,.99,1.,1.01,2.9)):
        theta,dj,phi,v = ray(th,R,r)
        a = ray(th+1e-5,R,r)[0]
        b = ray(th-1e-5,R,r)[0]
        assert abs(dj-(a-b)/2e-5) < 2e-7
        low = min(low,dj)
        n += 1
    print(f"{n} samples of the radial and polar transport; least polar derivative {low:.7f}")
    # A purely radial outgoing-coordinate receiver U with U^w=1 and U^r=2
    # is timelike on the cut. Fix w=T=0 and choose the equatorial normal ray.
    err = []
    for delta in 10.**(-np.arange(2,10,dtype=float)):
        r = 1-delta
        v = 2*(r+2*np.log(delta)+2/delta)
        R = v
        for j in range(4):
            R = v-ray(np.pi/2,R,r)[-1]
        def P(q):
            return 1/(q*q+1+np.sqrt((q*q+1)**2-(q-1)**2))
        e = (1+2*P(R)/R)/np.sqrt(1+2/R)
        omega = 1+2*(2*(r*r+1)/delta**2-P(r))
        err.append(abs(omega/(e*R**2)-0.5))
    assert np.all(np.diff(err) < 0) and err[-1] < 1e-7
    print(f"late reception limit error at gap 1e-9: {err[-1]:.3g}")


if __name__ == "__main__":
    kerr()
    weyl()
    symdiv()
    sweep()
