"""Small-history obstruction, radial identities, dimensions and rate tests."""
from math import exp, log, pi, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.special import gammaln, ive
from stencil import check


def lg(t):
    return 0. if t == 0 else -log(2*ive(1, t)/t)


def polar(t):
    return 2/pi*quad(lambda x: exp(-2*t*np.sin(x/2)**2)*np.sin(x)**2,
                     0, pi, epsabs=1.e-15, epsrel=1.e-12)[0]


def radial():
    peak = 0.
    for kappa in [.3, 1, 4, 8, 64, 1000]:
        for a in [.25, .9, 1., 1.125, 2., 16.]:
            vals = []
            for t in np.linspace(0., kappa, 21):
                raw = lg(t)-lg(a*t)
                corrected = raw+(a-1)*(lg(t)-lg(kappa))
                alt = lg(kappa)+a*(lg(t)-lg(kappa))+log(polar(a*t))
                peak = max(peak, abs(alt-corrected))
                vals.append(corrected)
                check(abs(corrected-raw) <= abs(a-1)*lg(kappa)+1.e-10,
                      'normalizer correction')
                if t >= kappa/2 and a >= 1:
                    check(raw <= 1.5*log(1.+1./t)-1.5*log(a), 'nondegenerate output volume')
            if a > 1:
                check(np.min(np.diff(vals)) > -1.e-10, 'corrected Laplace monotonicity')
                check(abs(vals[-1]-(lg(kappa)-lg(a*kappa))) < 1.e-12, 'endpoint')
            if a < 1:
                check(np.max(np.diff(vals)) < 1.e-10, 'upper tilt reverses order')
            if a == 2. and kappa >= 64:
                # At the zero mean the raw noise cost is exactly zero.
                check(lg(0.)-lg(a*0.) == 0. and vals[0] < -4.,
                      'raw versus corrected zero mean')
        # Density ratio over possible input fields at one pinned output.
        vals = [lg(t)-t+x*t for t in np.linspace(0., kappa, 11) for x in [-1., 0., 1.]]
        check(abs(max(vals)-min(vals)-2*kappa) < 1.e-11, 'last step likelihood oscillation')
    check(peak < 2.e-9, 'polar normalization')
    print('Bessel tilt, zero-mean foil and pinned oscillation passed, quadrature error', peak)


def gauge_count():
    # Count exactly the level-by-level trees, and the available
    # interior gauge freedom if the exterior is held fixed.
    for K in range(1, 80):
        m, n = 2**K, 16**K
        D = 147*(n-1)//15
        actual = 3*(4*sum(16**r for r in range(1, K+1))-(n-1))
        check(D == actual and 5*D == 49*(n-1), 'gauge count')
        interior = 3*(4*sum(16**r for r in range(1, K+1))-(m-1)**4)
        check(0 <= interior-D < 12*m**3, 'boundary gauge loss')
        columns = 3*m**2*(m-1)**2
        check(0 < 3*n-columns < 6*m**3, 'temporal curvature count')
        excess = 4*sum(8**r for r in range(1, K+1))
        check(excess < 5*m**3, 'summed seam cost')
    print('exact residual count 49/10 and boundary corrections passed')


def obstruction():
    # Independent hot output directions force an exponential loss on a
    # homogeneous small cell. Recover the full rate in the free radial model.
    mu = 49/10
    for K in [2, 4, 8, 16, 32, 64]:
        n = 16**K
        B = K+4.
        kap = [5.*(K+4.-j) for j in range(1, K+1)]
        check(min((j+1)*k/B for j, k in enumerate(kap)) > 1., 'running lower profile')
        check(sum(4*16.**(-j)*abs(lg(k)-1.5*log(B)) for j, k in enumerate(kap, 1)) < 2.,
              'logarithmic cost across precisions')
        if K <= 32:
            for a in [.15, 2., 8.]:
                cgf = -4.5*log(a)+sum(4*16.**(-j)*(lg(k)-lg(a*k))
                                        for j, k in enumerate(kap, 1))
                check(abs(cgf+mu*log(a)) < .6/K+1.5*16.**(-K), 'pressure slope')
        for x in [.001, 1., 4., 4.9, 5.3, 13., 80.]:
            a = mu/x
            rate = x-mu-mu*log(x/mu)
            check(abs((1.-a)*x+mu*log(a)-rate) < 1.e-11, 'Legendre transform')
            check(rate > -1.e-12, 'nonnegative rate')
        # Exact log probability of a small sum of tangent squares, by
        # the two elementary bounds on the incomplete gamma integral.
        h = B*B
        alpha = mu*(n-1)
        log_bound = alpha*log(h)-gammaln(alpha+1.)
        if K >= 4:
            rate = -log_bound/(n*log(n/h))
            check(abs(rate-mu) < 5./K, 'small-window tangent exponent')
            print('K and gamma small-window ratio', K, round(rate, 5))


def area_vs_volume():
    # Uniformity in exterior fields needs a genuine separation of
    # the 4D volume m^4 and the cost B*m^3 of a rough seam.
    good, wrong = [], []
    for K in [8, 16, 32, 64, 128]:
        m = 2**K
        good.append(K/m)
        wrong.append(m**4/m)
    check(good[-1] < 1.e-32 and wrong[-1] > 1.e100, 'seam cost foil')
    # Positive transition tilt correction is substantial if a fixed
    # precision replaces the weak first stages.
    lambda_one = lg(1.)-lg(2.)
    check(abs(lambda_one+1.5*log(2.)) > .2, 'fixed precision counterexample')
    print('surface versus volume and fixed-precision foil passed')


if __name__ == '__main__':
    radial()
    gauge_count()
    obstruction()
    area_vs_volume()
