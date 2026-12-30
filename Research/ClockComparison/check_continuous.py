"""Checks for continuous.tex. Independent integral identities and stress cases."""
from math import pi
import numpy as np
from scipy.integrate import quad
from scipy.integrate import solve_ivp

rng = np.random.default_rng(250043)


def polar_shift():
    # Flat slicing with translation. The forward momentum y coordinate
    # is constant, so the speed and arrival strip can be integrated exactly.
    for n in (2, 3, 4, 6):
        m = n-1
        for _ in range(120):
            M = rng.normal(size=(n, n))
            a = M.T @ M + np.eye(n)
            U = np.linalg.inv(np.linalg.cholesky(a).T)
            w = rng.normal(size=n)
            w /= np.linalg.norm(w)
            shift = rng.normal(size=n)
            shift *= .25/np.linalg.norm(shift)
            N = rng.uniform(.5, 3)
            B = N*U@shift
            # slope l satisfies null incidence, before optional shrinking
            g = rng.normal(size=n)
            g /= np.linalg.norm(g)
            l = np.linalg.solve(U.T, g)/(N*(1-g@shift))
            l *= rng.choice([1., .9, .0])
            v = -B+N*U@w
            h = 1-l@v
            assert h > 0
            # z=(f(y)-u, y-u v)
            Z = np.eye(n+1)
            Z[:n, -1] = -v
            Z[-1, :n] = l
            Z[-1, -1] = -1.
            assert abs(np.linalg.det(Z)+h) < 1.e-12
            # moving pole normalized volume with J_s=(sN)^(n-1)
            val = quad(lambda s: m*(s*N)**m*N*h, 0., 1.)[0]/m
            assert abs(n*val/(N**n*h)-1) < 1.e-12
        print("shifted free phase and limiting incidence", 120, "spatial dimension", n)


def angular_and_moments():
    for n in (2, 3, 4, 6):
        m = n-1
        M = 2048
        low = 0.
        for _ in range(80):
            # Random cut before one, abrupt changes of energy and angular outliers.
            k = int(rng.integers(M//2, M))
            b = np.exp(rng.uniform(-13, 13, k))
            mask = rng.random(k) > rng.uniform(.001, .25)
            eta = (~mask).sum()/M
            length = b.sum()/M
            lr = b[mask].sum()/M
            br = (b[mask]**n).sum()/M
            alln = (b**n).sum()/M
            assert lr**n <= br*(1+1.e-12)
            assert length**n <= (k/M)**m*alln*(1+1.e-12)
            err = length**n-lr**n
            assert err <= n*eta**(m/n)*alln + 1.e-12*alln
            loss = .67
            lower = loss*length**n
            dopt = length**n-lower
            right = br-(br-lr**n)-dopt+err
            assert abs(lower-right) < 1.e-12*alln
            low += abs(err)/alln
            x = b/np.exp(2)
            slack = (1+m*x**n)/n-x**m
            assert np.min(slack-.03*abs(x-1)**n) >= -1.e-14
            waves = rng.normal(size=(k, n))
            waves /= np.linalg.norm(waves, axis=1)[:, None]
            chord = waves.mean(axis=0)
            E = chord/np.linalg.norm(chord)
            error = np.mean(np.sum((waves-E)**2, axis=1))
            assert abs(error-2*(1-np.linalg.norm(chord))) < 1.e-12
        assert low > 0
        print("80 arbitrary speed/cut profiles and chord identities", n)

        # Small discarded affine length need not give a small discarded nth moment.
        for r in [1.e-6, 1.e-9, 1.e-12]:
            b = r**(-1./n)
            assert r*b < .02 and r*b**n > .999999
    print("retained-length versus discarded-moment example")


def reciprocity():
    for m in (2, 3):
        W = rng.normal(size=(m, m))
        V = rng.normal(size=(m, m))
        def ode(x, y):
            arr = y.reshape(2, m, m)
            K = .4*(np.cos(4*x)*W+np.sin(7*x)*V)
            K = K+K.T
            K -= np.eye(m)*np.trace(K)/m
            return np.stack([arr[1], -K@arr[0]]).ravel()
        ini = np.stack([np.zeros((m, m)), np.eye(m)]).ravel()
        for e in np.geomspace(1.e-5, 1.e5, 18):
            F = solve_ivp(ode, (0., 1.), ini, rtol=2.e-12, atol=1.e-15)
            H = solve_ivp(ode, (1., 0.), -e*ini, rtol=2.e-12,
                          atol=min(e, 1.)*1.e-15)
            A = F.y[:m*m, -1].reshape(m, m)
            B = H.y[:m*m, -1].reshape(m, m)
            assert np.linalg.norm(B.T/e-A) < 1.e-9
            assert .8 < np.linalg.det(A) < 1
            assert abs(np.linalg.det(B)/e**m-np.linalg.det(A)) < 1.e-9
        print("noncommuting tidal matrices, reciprocal area exponents", m, 18)


def weighted_tidal():
    # A vacuum plane wave on x in (0,1]. The signed eigenprofiles are
    # +/- beta(1-beta)x^(beta-2). Compare the two primitive energies.
    for b in [.16, .32, .46]:
        ts = np.geomspace(1.e-1, 1.e-19, 30)
        def moment(p):
            return (1-ts**(p+1))/(p+1)
        def energy(w):
            return 2*b*b*(moment(w+2*b-2)-2*moment(w+b-1)+moment(w))
        assert energy(0)[-1] > 10*energy(0)[0] and energy(1)[-1] < .5
        assert np.min(np.diff(energy(1))) > -1.e-12
        print("primitive at power", b, "weighted", round(energy(1)[-1], 5),
              "unweighted", float(energy(0)[-1]))


if __name__ == "__main__":
    polar_shift()
    angular_and_moments()
    reciprocity()
    weighted_tidal()
