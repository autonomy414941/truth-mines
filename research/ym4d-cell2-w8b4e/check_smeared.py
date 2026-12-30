"""Multisite checks of the short-cell filters and diffuse edge derivatives."""
from math import comb, factorial, prod
from itertools import product
from fractions import Fraction as F
import numpy as np
from line_lab import star, su, norm, inner

rng = np.random.default_rng(3140)


def need(x, *args):
    if not x:
        raise ArithmeticError(args)


def close(a, b, eps=1.e-9):
    need(abs(a-b) < eps*max(1., abs(a), abs(b)), a, b)


def column(d):
    return su(rng.normal(size=(d, 4))).reshape(2*d, 2)/np.sqrt(d)


def raw(d, e, f, err=.003):
    g = rng.normal(size=(d, d, 4))
    U = su(g)*np.linalg.norm(g, axis=2)[:, :, None, None]
    return e@star(f)+err*U.transpose(0, 2, 1, 3).reshape(2*d, 2*d)/d


def top(A, p):
    B = A@star(A)
    if p == 0:
        _, vec = np.linalg.eigh(B)
        return vec[:, -2:]@star(vec[:, -2:])
    E = 4*(B-B@B)
    H = B.copy()
    W = B-np.eye(len(B))/2
    for j in range(1, p+1):
        W = W@E
        H += W*(comb(2*j, j)/4**j)
    return H


def connect(X, D, Y, p):
    W = top(X, p)@D@top(Y, p)
    if p == 0:
        return W/norm(W)
    s = 1.-norm(W)**2
    z = sum(comb(2*j, j)*s**j/4**j for j in range(p+1))
    return W*z


def path(cols, A, p, t, direction, l=1):
    W = top(cols[0], p)
    n = len(cols)-1
    for j in range(n):
        X = cols[j]+t*direction if j == l else cols[j]
        Y = cols[j+1]+t*direction if j+1 == l else cols[j+1]
        W = W@connect(X, A[j], Y, p)
    return W


def checks():
    d = 8
    first = column(d)
    I = np.eye(2*d)
    eye = [I]*4
    plus = []
    cases = 0
    for h in (0., .0001, .001, .01, .05):
        for _ in range(12):
            C = [raw(d, first, column(d), h) for _ in range(5)]
            D = raw(d, column(d), column(d), .1)
            f = lambda t, p: path(C, eye, p, t, D)
            step = .0001
            derivative = lambda p: (8*(f(step, p)-f(-step, p))
                                    -f(2*step, p)+f(-2*step, p))/(12*step)
            deriv = derivative(0)
            approx = derivative(22)
            need(norm(deriv-approx) < 2.e-8)
            close(norm(f(0., 0)), 1.)
            # At a flat neighbor, the first derivative in an internal
            # projector disappears after contraction with the two links.
            need(norm(deriv) <= 20*h+1.e-9)
            if h == 0:
                # Before normalization the second derivative need not vanish.
                second = (f(step, 0)+f(-step, 0)-2*f(0., 0))/step**2
                # With identical external frames a path through a single
                # perturbed intermediate projector can be exactly unchanged.
                need(norm(second) < 1.e-5)
                left = top(C[0], 0)
                U = top(C[1]+step*D, 0)
                plus.append(norm(left@U@left-left)/step**2)
            cases += 1
    need(max(plus) > .001)
    print(cases, "isolated-node derivatives and nonlinear filter tests passed")


def diffuse():
    for d in (2, 3, 6, 9, 15):
        a, b = column(d), column(d)
        total = 0
        for j in range(d):
            for q in np.eye(4):
                T = np.zeros((2*d, 2*d), dtype=complex)
                T[2*j:2*j+2, 2*j:2*j+2] = su(q)
                total += norm(star(a)@T@b)**2
        close(total, 4./d)
        # A concentrated line loses the 1/d.
        x = np.zeros_like(a)
        x[:2] = np.eye(2)
        tot = 0
        for q in np.eye(4):
            T = np.zeros((2*d, 2*d), dtype=complex)
            T[:2, :2] = su(q)
            tot += norm(star(x)@T@x)**2
        close(tot, 4.)
    print("row derivative loads 4/d vs 4 passed")


def tensor_gram():
    # Exact calculation for arbitrary odd tensor powers. Removing the sign
    # by taking an even power invalidates the moment argument.
    b = 10
    x = [F(-2, 5), F(0), F(2, 3)]
    for degree in (1, 3, 5, 7):
        K = np.zeros((3, 3))
        for i, j in product(range(3), repeat=2):
            r = x[i]-x[j]
            values = [F(factorial(k)*comb(degree, k)**2, b**k)*
                       (-r*r)**(degree-k) for k in range(degree+1)]
            need(values[0] == -r**(2*degree))
            K[i, j] = np.exp(-float(b*r*r)/2)*float(sum(values))
        need(np.min(np.linalg.eigvalsh(K)) > -1.e-12)
    need((-F(2, 3)**2)**2 > 0)
    # Independent per-group rescaling in the Fock product estimate.
    for deg in product(range(4), repeat=4):
        loads = (1, 2, 3, 5)
        total = prod(d**a for d, a in zip(loads, deg))
        def multinomial(d, a):
            return sum(F(factorial(a), prod(factorial(b) for b in bins))
                       for bins in product(range(a+1), repeat=d) if sum(bins) == a)
        need(prod(multinomial(d, a) for d, a in zip(loads, deg)) == total)
    print("odd tensor Gram and 256 multigroup convolutions passed")


if __name__ == "__main__":
    checks()
    diffuse()
    tensor_gram()
