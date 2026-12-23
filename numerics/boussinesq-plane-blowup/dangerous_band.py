# One modulated layer, with the along-layer grid fine enough to contain the whole dangerous band (kappa up to 0.5).
import numpy as np, sys, time
from scipy import fft as F
d, kap, a = 0.1, 2e-4, 0.5
def run(kind, noise, ny=8192, nz=24):
    t0 = time.time()
    Y = 2*np.pi*np.arange(ny)/ny; z = 2*np.pi*np.arange(nz)/nz; YY, Z = np.meshgrid(Y, z, indexing='ij')
    m = np.fft.fftfreq(ny, 1/ny); l = np.arange(nz//2+1); ky = kap*m[:, None]; kz = l[None, :].astype(float)
    k2 = ky**2+kz**2; k2i = np.where(k2 > 0, 1/np.where(k2 > 0, k2, 1), 0); mask = (np.abs(m)[:, None] < ny/3) & (kz < nz/3)
    f = lambda q: F.rfft2(q); g = lambda q: F.irfft2(q, s=(ny, nz))
    shape = 1+a*np.cos(YY) if kind == 'smooth' else 1+a*(np.abs((YY/np.pi) % 2-1)*2-1)   # analytic or triangle wave
    th = -shape*np.sin(Z); T0 = f(th)*mask
    if noise:
        n = f(np.random.default_rng(0).standard_normal(th.shape))*mask; n[0, 0] = 0; T0 = T0+n*noise/np.max(np.abs(g(n)))
    w, t = np.zeros_like(T0), T0; sd, cd = np.sin(d), np.cos(d)
    def rhs(w, t):
        psi = w*k2i; U, V = g(1j*kz*psi), g(-1j*ky*psi)
        nl = lambda q: f(U*g(1j*ky*q)+V*g(1j*kz*q))*mask
        return -nl(w)+cd*1j*ky*t+sd*1j*kz*t, -nl(t)
    dt = 0.1; n = int(round(2/d/dt)); am = np.abs(m)*kap
    def show(i):
        q = g(t); amp = np.abs(np.fft.fft(q, axis=0)/ny).max(axis=1)
        b = [amp[(am >= lo) & (am < hi)].max() for lo, hi in ((.002, .004), (.01, .03), (.03, .1), (.1, .3), (.3, .54))]
        T = i*dt; pred = kap*d*T**4/24*np.max(np.abs(a*np.sin(Y)*(1+a*np.cos(Y))**2))
        print(f"  t={T:4.1f} sup error {np.max(np.abs(q-th)):.2e} (formula {pred:.2e})  bands", " ".join("%.1e" % x for x in b))
    print(f"{kind}, noise={noise:g}: d={d} kap={kap:g}; bands of along-layer wavenumber .002-.004 .01-.03 .03-.1 .1-.3 .3-.54")
    for i in range(n+1):
        if i % (n//4) == 0: show(i)
        if i == n: break
        a1 = rhs(w, t); a2 = rhs(w+dt/2*a1[0], t+dt/2*a1[1]); a3 = rhs(w+dt/2*a2[0], t+dt/2*a2[1]); a4 = rhs(w+dt*a3[0], t+dt*a3[1])
        w = w+dt/6*(a1[0]+2*a2[0]+2*a3[0]+a4[0]); t = t+dt/6*(a1[1]+2*a2[1]+2*a3[1]+a4[1])
    print("  (%.0f s)" % (time.time()-t0))
run(sys.argv[1], float(sys.argv[2]))
