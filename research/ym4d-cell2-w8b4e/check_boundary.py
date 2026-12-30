"""Critical sheet rates. Fixed spectra, edge-layer roots and negative tests."""
import mpmath as mp


def need(x, *data):
    if not x:
        raise ArithmeticError(data)


mp.mp.dps = 80
c = 11/(3*mp.pi**2)
k = 2/c
a = mp.mpf(51)/121
h = mp.pi/(2*k)


def root(p, log2_length, y):
    # An entire (in w before the reciprocal change of variables) neutral
    # and an odd mode with an additional power of the coupling in its rate.
    # n=L^2, L=2^log2_length. Work in a local chart at w=i*y.
    t = c*log2_length*mp.log(2)
    d = t**p
    first = 1+mp.exp(-1j*y)
    phase = mp.exp(-1j*y*d)
    s0 = -mp.log(-first/phase)
    def coupling(s):
        return t-mp.log(1j*y+s/d)/k
    def f(s):
        w = 1j*y+s/d
        return 1+mp.exp(-w)+mp.exp(-coupling(s)**p*w)
    z = mp.findroot(f, s0, tol=mp.mpf("1e-49"), maxsteps=50)
    need(abs(f(z)) < mp.mpf("1e-48"))
    beta = coupling(z)
    need(abs(mp.exp(2*log2_length*mp.log(2)-k*beta)-(1j*y+z/d))
         < mp.mpf("1e-48"))
    need(abs((h-abs(beta.imag))*k-mp.atan2(z.real/d, y+z.imag/d)) < mp.mpf("1e-40"))
    return abs(z-s0), z.real, h-abs(beta.imag), t-beta.real


def boundary():
    y = mp.pi-mp.mpf('.35')
    for p in (mp.mpf('.25'), mp.mpf('.5'), mp.mpf('.7'), 2*a):
        errors = []
        for j in (5, 10, 15, 20):
            result = root(p, 10**j, y)
            err, re, margin, cap = result
            need(re > 0 and margin > 0 and cap > 0, p, j, result)
            errors.append(err)
        need(errors[-1] < .002 and errors[-1] < errors[0]/50)
        print("p", mp.nstr(p, 9), "errors", *(mp.nstr(v, 5) for v in errors),
              "last margin", mp.nstr(margin, 5))
    # At p=1 there is an order-one damping in the same chart. Merely
    # applying the p<1 unit-phase formula predicts the wrong sign here.
    y = mp.pi-mp.mpf('.8')
    err, re, margin, cap = root(mp.mpf(1), 10**8, y)
    target = -mp.log(abs(1+mp.exp(-1j*y)))-y*h
    need(target < 0 < -mp.log(abs(1+mp.exp(-1j*y))))
    need(abs(re-target) < mp.mpf('1e-5') and margin < 0)
    print("unit-power foil, limiting real part", mp.nstr(target, 8))


def discrete():
    # Ordinary ratio from one neutral ground and one excitation.
    for m in (0, 1, 100, 10000):
        z = mp.mpc('.0001', (2*m+1)*mp.pi/2)
        v = mp.exp(-z)
        need(abs((1+v)**2/(1+v*v)) > 9000)
    # A two-level odds ratio cannot be uniformly bounded through the
    # edge in complex time. Mean square = geometric series by Parseval.
    for x in (mp.mpf('1'), mp.mpf('.1'), mp.mpf('.01'), mp.mpf('.001')):
        r = mp.exp(-x)
        mean = mp.quad(lambda t: abs(r/(mp.exp(1j*t)+r))**2,
                       [0, mp.pi-x, mp.pi, mp.pi+x, 2*mp.pi])/(2*mp.pi)
        need(abs(mean-1/mp.expm1(2*x)) < mp.mpf('1e-45'))
    # A neutral degeneracy appearing earlier on the real axis cannot
    # just be substituted in the limiting odd formula on the strip.
    for p in (mp.mpf('.2'), 2*a):
        t = mp.mpf('1e10')
        x = t**(-p/2)
        # First choose the neutral transition. The odd term drops out
        # on the real interval, but its modulus returns at the edge.
        real = mp.exp(-x*(t-mp.log(x)/k)**p)
        w = x*1j
        edge = abs(mp.exp(-w*(t-mp.log(w)/k)**p))
        need(real < mp.mpf('.00005') and edge > mp.mpf('.98'))
    print("ordinary ratio, Dirichlet mean square and real-only foil passed")


if __name__ == "__main__":
    boundary()
    discrete()
