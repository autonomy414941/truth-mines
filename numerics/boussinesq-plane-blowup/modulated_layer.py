# Full nonlinear Boussinesq for ONE layer modulated slowly along its length (no wave on top).
# Frame: z across the layer, y = Y/kap along it (Y has period 2 pi); buoyancy direction (-sin d, cos d).
# Data: u = 0, theta = -(1 + a cos Y) sin z.   kap = 0 solution: theta frozen, U = sin(d) t (1 + a cos Y) sin z.
import numpy as np, sys
from scipy import fft as F
def run(d, kap, a, noise, nz=48, ny=192, seed=0):
    Y = 2*np.pi*np.arange(ny)/ny; z = 2*np.pi*np.arange(nz)/nz; YY, Z = np.meshgrid(Y, z, indexing='ij')
    m = np.fft.fftfreq(ny, 1/ny); l = np.arange(nz//2+1); ky = kap*m[:, None]; kz = l[None, :].astype(float)
    k2 = ky**2+kz**2; k2i = np.where(k2 > 0, 1/np.where(k2 > 0, k2, 1), 0)
    mask = (np.abs(m)[:, None] < ny/3) & (kz < nz/3)
    f = lambda q: F.rfft2(q, workers=2); g = lambda q: F.irfft2(q, s=(ny, nz), workers=2)
    th = -(1+a*np.cos(YY))*np.sin(Z); T0 = f(th)
    if noise:
        r = np.random.default_rng(seed); n = f(r.standard_normal(th.shape))*mask; n[0, 0] = 0
        T0 = T0 + n*noise/np.max(np.abs(g(n)))
    T0 = T0*mask; W0 = np.zeros_like(T0); sd, cd = np.sin(d), np.cos(d)
    def rhs(w, t):
        psi = w*k2i                                  # w = d_y W - d_z U = -lap psi with U = psi_z, W = -psi_y
        U, V = g(1j*kz*psi), g(-1j*ky*psi)
        nl = lambda q: f(U*g(1j*ky*q)+V*g(1j*kz*q))*mask
        return -nl(w)+cd*1j*ky*t+sd*1j*kz*t, -nl(t)
    T = 2/d; dt = 0.05; n = int(round(T/dt)); w, t = W0, T0; out = []
    for i in range(n+1):
        if i % (n//4) == 0:
            q = g(t); amp = np.abs(np.fft.fft(q, axis=0)/ny).max(axis=1)   # size of each harmonic in Y
            out.append((i*dt, np.max(np.abs(q-th)), [amp[j] for j in (2, 4, 8, 16, 32, 60) if j < ny]))
        if i == n: break
        k1 = rhs(w, t); k2_ = rhs(w+dt/2*k1[0], t+dt/2*k1[1]); k3 = rhs(w+dt/2*k2_[0], t+dt/2*k2_[1]); k4 = rhs(w+dt*k3[0], t+dt*k3[1])
        w = w+dt/6*(k1[0]+2*k2_[0]+2*k3[0]+k4[0]); t = t+dt/6*(k1[1]+2*k2_[1]+2*k3[1]+k4[1])
        if not np.isfinite(t[1, 1]): out.append((i*dt, np.inf, [])); break
    print(f"d={d} kap={kap:g} a={a} noise={noise:g}   (time, sup|theta-theta_0|, harmonics m=2,4,8,16,32,60)")
    for o in out: print("  t=%5.1f  %.2e  " % o[:2], " ".join("%.1e" % x for x in o[2]))
    sys.stdout.flush()
if __name__ == "__main__": run(*map(float, sys.argv[1:5]))
