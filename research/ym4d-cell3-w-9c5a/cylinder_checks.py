"""Stress tests of spatial reflection and temporal mixing on a Wilson cylinder.

No result below estimates a running coupling, a polymer norm, or a mass.
"""

from itertools import permutations
from math import pi, sin

import numpy as np


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def leg_sign(p):
    return (-1)**sum(a > b for i, a in enumerate(p) for b in p[i+1:])


def epsilon_contraction(M):
    perm = list(permutations(range(3)))
    return sum(leg_sign(p)*leg_sign(q)*np.prod([M[x, y] for x, y in zip(p, q)])
               for p in perm for q in perm)


def time_white_foil():
    # A white-in-time, spatially massless link potential. curl and current
    # satisfy all the linear Ward identities and the current is O(|q|^2).
    # A small positive spatial mass here regularizes the finite torus zero mode.
    rng = np.random.default_rng(74115)
    for _ in range(45):
        q = rng.uniform(-np.pi, np.pi, 4)
        z = np.expm1(1j*q)
        s, x = sum(abs(z)**2), sum(abs(z[1:])**2)
        P = np.eye(4)-np.outer(z, z.conj())/s
        D = np.array([z[i]*np.eye(4)[k]-z[k]*np.eye(4)[i]
                      for i in range(4) for k in range(i+1, 4)])
        Q = D@D.conj().T/x
        H = x*P
        joint = np.block([[Q, D], [D.conj().T, H]])
        check(np.linalg.eigvalsh(joint).min() > -1.e-10, 'mixed Ward block')
        check(np.linalg.norm(H, 2) <= s+1.e-11 and np.linalg.norm(H@z) < 1.e-11,
              'current quadratic bound')
    N = 48
    u = 2-2*np.cos(2*pi*np.arange(N)/N)
    g = np.fft.ifftn(1/(u[:, None, None]+u[None, :, None]+u[None, None, :]+.01)).real
    # For separated times the three electric readings are independent.
    # In the normal spatial reflection each has the reversed orientation.
    a = 2*g[5, 0, 0]
    matrix = a*np.eye(3)
    signed = -epsilon_contraction(matrix)
    check(a > .01 and signed < -1.e-6, 'reflection must fail in the foil')
    # Even a single sign-indefinite cross matrix is not enough to contradict
    # the determinant inequality. A common positive symmetric part is enough.
    check(-epsilon_contraction(np.diag([-1., 2., 3.])) > 0, 'pseudoscalar sign')
    for _ in range(20):
        x, y = rng.normal(size=(2, 3, 3))
        M = x.T@x+np.eye(3)+y-y.T
        check(abs(epsilon_contraction(M)-6*np.linalg.det(M)) < 1.e-8, 'mixed determinant')
        check(np.linalg.det(M) >= 1-1.e-10, 'positive symmetric part')
    print('spatially massless time-white foil, signed determinant', signed)


def hidden_axis():
    # A common random rotation of this array is latent. In its own frame,
    # X(x)=v(x) G(x) with a stationary scalar G. Pair matrices are not
    # stationary even though all traces are stationary, and normal shifts act
    # with frequencies 0 and +/-2 omega. The narrow arc removes the latter.
    N = 72
    x = np.arange(N)
    q = 2*pi*np.fft.fftfreq(N)
    a = 2*pi*9*x/N
    v = np.column_stack([np.cos(a), np.sin(a), 0*a])
    h = 1/(2.4-2*np.cos(q))
    cov = np.fft.ifft(h)[(x[:, None]-x[None, :]) % N].real
    pair = np.einsum('xa,yb,xy->xyab', v, v, cov)
    def shift(P):
        return np.roll(P, (1, 1), axis=(0, 1))
    check(np.max(abs(np.trace(shift(pair)-pair, axis1=2, axis2=3))) < 1.e-12,
          'trace stationarity')
    check(np.max(abs(shift(pair)-pair)) > .25, 'nonstationary conditional colors')
    for width, expected in [(4, True), (13, False)]:
        kernel = np.fft.ifft(abs(np.fft.fftfreq(N)*N) <= width).real
        S = kernel[(x[:, None]-x[None, :]) % N]
        smooth = np.einsum('jx,ky,xyab->jkab', S, S, pair, optimize=True)
        err = np.max(abs(shift(smooth)-smooth))
        check((err < 1.e-11) == expected, 'frequency selection')
        print('normal cutoff width, conditional stationarity error', width, err)


def fejer_and_time():
    Np = 8192
    q = 2*pi*np.fft.fftfreq(Np)
    rng = np.random.default_rng(155812)
    s = 4*np.sin(q/2)**2
    def kernel(N, u):
        return N*np.sinc(N*u/(2*pi))**2/np.sinc(u/(2*pi))**2
    for N in [8, 9, 64, 513]:
        f = kernel(N, q)
        odd = sum((1-l/N)*np.cos(l*q) for l in range(1, N, 2))
        check(max(abs(odd-.25*(f-np.roll(f, Np//2)))) < 1.e-9,
              'reflected odd lags and pi alias')
        check(max(s*f) <= 4/N+1.e-11, 'one normal derivative')
        check(odd[Np//2] <= -.23*N and odd[0] >= .23*N, 'checkerboard failure')
    # Arbitrary nonnegative trig polynomials in a bounded degree.
    # A larger degree cannot use the same uniform lower constant.
    powers = np.exp(1j*np.arange(4)[:, None]*q)
    c = 4*sin(pi/28)**2/14
    low = np.inf
    for _ in range(100):
        a, b = rng.normal(size=(2, 4))
        z = abs((a+1j*b)@powers)**2
        ratio = (z*s).mean()/z[0]
        low = min(low, ratio)
        check(ratio >= c, 'time derivative has positive price')
    g = kernel(128, q)
    check((g*s).mean()/g[0] < c, 'high temporal degree foil')
    print('time polynomial lower constant and smallest sampled ratio', c, low)


def magnetic_recovery():
    # Evaluate the closure bound on a time-white potential. Integrate the
    # normal frequency and transverse annulus by independent finite rules.
    for j in range(2, 8):
        delta = 2.**(-j)
        N = int(4/delta)
        q = 2*pi*np.fft.fftfreq(16*N)
        sn = 4*np.sin(q/2)**2
        W = N*np.sinc(N*q/(2*pi))**2/np.sinc(q/(2*pi))**2
        W *= abs(q) < 1
        u = np.linspace(1, 1.5, 24, endpoint=False)+1./96
        v = np.linspace(-.5, .5, 24, endpoint=False)+1./48
        p2, p3 = np.meshgrid(u*delta, v*delta)
        s2, s3 = 4*np.sin(p2/2)**2, 4*np.sin(p3/2)**2
        A = s2.ravel()+s3.ravel()
        G = 1/(sn[:, None]+A)
        area = delta**2
        projected = (2*G).mean()*area
        strong = (2*G*W[:, None]).mean()*area
        d2E1 = (2*G*s2.ravel()*W[:, None]).mean()*area
        d1E2 = (2*G*sn[:, None]*W[:, None]).mean()*area
        check(d1E2 <= 4*projected/N+1.e-12, 'normal derivative estimate')
        check(strong > .4 and d2E1 > .5*area, 'electric bulk')
        print('annulus, full projected mass, filtered electric energy', delta, projected, strong)


if __name__ == '__main__':
    time_white_foil()
    hidden_axis()
    fejer_and_time()
    magnetic_recovery()
