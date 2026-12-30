"""Finite checks of endpoint phase compensation and buffered transfer.
Run with NumPy. Synthetic configurations, no inference on Wilson statistics.
"""
from math import factorial
import numpy as np
from line_lab import star, su, norm, inner

rng = np.random.default_rng(280013)

def require(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def close(a, b, eps=3.e-11):
    require(abs(a-b) <= eps*max(1., abs(a), abs(b)), a, b)


def column(d):
    q = rng.normal(size=(d, 4))
    return (su(q)*np.linalg.norm(q, axis=1)[:, None, None]).reshape(2*d, 2)/np.linalg.norm(q)


def phase_checks():
    trials = 0
    for d in (1, 2, 3, 13):
        for j in range(200):
            x, t = column(d), column(d)
            y, w = column(d), column(d)
            f, g = (su(rng.normal(size=4))*rng.random() for _ in range(2))
            if j % 5 == 0:
                y, w = x, t
                g = -f
            a, b = star(x)@y, star(t)@w
            u, v = x@f@star(t), y@g@star(w)
            s = norm(a)*norm(b)
            aligned = a@g@star(b)/s
            A = x@star(x)@v@t@star(t)-u
            B = y@star(y)@u@w@star(w)-v
            lhs = inner(A, B)
            rhs = .5*s*((1-s)**2*(norm(f)**2+norm(g)**2)
                        -(1+s**2)*norm(f-aligned)**2)
            close(lhs, rhs)
            p = x@star(x)-y@star(y)
            q = t@star(t)-w@star(w)
            require(1-s <= .5*(norm(p)**2+norm(q)**2)+1.e-13)
            if j % 5 == 0:
                close(lhs, -4*norm(f)**2)
            trials += 1
    # Omitting the positive correction fails for nonorthogonal, distinct frames.
    x, t = column(6), column(6)
    y, w = column(6), column(6)
    a, b = star(x)@y, star(t)@w
    s = norm(a)*norm(b)
    f = su(rng.normal(size=4))
    g = star(a)@f@b/s
    u, v = x@f@star(t), y@g@star(w)
    A = x@star(x)@v@t@star(t)-u
    B = y@star(y)@u@w@star(w)-v
    close(inner(A, B), s*(1-s)**2)
    require(inner(A, B) > .01)
    # A sine of the relative angle misses a reversed line completely.
    close(inner(f, -f)**2, 1.)
    close(norm(f-(-f))**2, 4.)
    print(trials, "pair identities, unequal frames and reversed sign foils passed")


def variable_gram():
    # At each site X choose a completely different polynomial Q_X.
    x = np.linspace(-1, 1, 15)
    beta = 2.4
    kernel = np.exp(-beta*(x[:, None]-x[None, :])**2/2)
    for degree in (0, 1, 3, 4, 7):
        for _ in range(20):
            p = rng.normal(size=(len(x), degree+1))
            gram = np.zeros_like(kernel)
            for k in range(degree+1):
                C = np.array([np.polynomial.polynomial.polyval(
                    x, np.polynomial.polynomial.polyder(row, k)) for row in p])
                gram += C*C.T/(beta**k*factorial(k))
            require(min(np.linalg.eigvalsh(gram*kernel)) > -1.e-10)
    x = np.array([[-1.], [1.]])
    M = np.exp(-(x-x.T)**2/2)*(1-(x-x.T)**2)
    require(M[0, 1] < 0 and min(np.linalg.eigvalsh(M)) > 0)
    print("100 variable differential Gram checks and off-diagonal foil passed")


def tangents():
    # A single changed quaternion line on a straight string.
    powers = []
    d = 7
    for _ in range(100):
        x, y = column(d), column(d)
        y -= x@(star(x)@y)
        y /= norm(y)
        for h in (0., .001, .01, .1, .4):
            nxt = np.cos(h)*x+np.sin(h)*y
            der = y@star(x)+x@star(y)
            close(norm(der), np.sqrt(2.))
            close(norm(star(x)@der@x), 0.)
            close(norm(star(nxt)@der@x), abs(np.sin(h)))
            close(norm(star(nxt)@der@nxt), np.sin(2*h))
            powers.append(norm(star(nxt)@der@nxt))
        # Without small neighbor mismatch the first-order loss is real.
        require(powers[-1] > .7)
    print("isolated tangent cancellation and its large-angle failure passed")


def powers():
    for _ in range(1250):
        a = rng.exponential(size=13)
        a /= sum(a)
        x = rng.normal(size=13)
        for h in (2, 4, 8, 20):
            require(a@(x**h) >= h*(a@x)-(h-1)-1.e-11)
        err = a@((x-1)**2)
        require(err >= 0)
    require((-3)**3 < 3*(-3)-2)
    # Even t Jensen works for either sign, including when the first moment
    # is positive but one atom is very negative. The odd power can be negative.
    x, a = np.array([-10., 1.]), np.array([.01, .99])
    require(a@x > 0 and a@(x**3) < 0)
    print("5000 even power tests and signed odd-power foils passed")


def buffered():
    # T has a pointwise positive kernel and a commuting parity involution.
    # W is a directed parity-changing slab bounded pointwise by T^m.
    mpow = np.linalg.matrix_power
    tests = 0
    asymmetry = 0
    for _ in range(35):
        d = 4
        U, V = rng.random((d, d)), rng.random((d, d))
        T = np.block([[U, V], [V, U]])
        T = T@T.T
        T /= max(np.linalg.eigvalsh(T))
        J, I = np.zeros((d, d)), np.eye(d)
        P = (np.eye(2*d)-np.block([[J, I], [I, J]]))/2
        for L, m in ((14, 2), (24, 5), (36, 7)):
            Z = np.trace(mpow(T, L))
            q = np.trace(mpow(T[:d, :d]-T[:d, d:], L))/Z
            A, B = 2*rng.random((2, d, d))-1
            W = np.block([[A, B], [-B, -A]])*mpow(T, m)
            require(np.linalg.norm(P@W-W@(np.eye(2*d)-P)) < 1.e-11)
            power = lambda t: mpow(T, t)
            R = L-2*m
            C = np.array([np.trace(power(R-s)@W@power(s)@W.T)/Z for s in range(R+1)])
            asymmetry = max(asymmetry, max(abs(C-C[::-1])))
            require(min(C) >= -1.e-13 and max(C) <= 1+1.e-13)
            require(np.all(C[1:-1]**2 <= C[:-2]*C[2:]+1.e-14))
            for D in (W, W.T):
                Dodd = lambda s: np.trace(power(R-s)@D@P@power(s)@D.T)/Z
                require(Dodd(L//2)**2 <= q+1.e-13)
            require(C[R//2] <= 2*max(q, 0.)**(R/(2*L))+2.e-12)
            tests += 1
    require(asymmetry > 1.e-5)
    print(tests, "buffered midpoint tests, directed asymmetry", round(asymmetry, 5))


if __name__ == "__main__":
    phase_checks()
    variable_gram()
    tangents()
    powers()
    buffered()
