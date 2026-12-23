# Power series in kap of the nonlinear modulated layer: theta = sum kap^n theta_n(t,Y,z), with
# theta(0) = -(1 + a cos Y) sin z, u(0) = 0, y = Y/kap and buoyancy direction (-sin d, cos d).
# The coefficients are evolved together with truncated power-series arithmetic. The ratios |theta_(n+1)|/|theta_n|
# at t = 2/d stay bounded only if the expansion in slow derivatives converges.
import numpy as np, sys, time
from scipy import fft as F
def run(d, M, steps, a=0.5, bw=2):
    t0 = time.time(); ny = F.next_fast_len(3*(bw*(M+1)+2)); nz = F.next_fast_len(3*(2*(M+1)+2)); nz += nz % 2
    Y = 2*np.pi*np.arange(ny)/ny; z = 2*np.pi*np.arange(nz)/nz; YY, Z = np.meshgrid(Y, z, indexing='ij')
    m = np.fft.fftfreq(ny, 1/ny)[:, None]; l = np.arange(nz//2+1)[None, :].astype(float); sd, cd = np.sin(d), np.cos(d)
    li2 = np.where(l > 0, 1/np.where(l > 0, l**2, 1), 0); nn = np.arange(M+1)[:, None, None]
    # order n has at most 2n+1 harmonics in Y; one extra order is kept for products that are shifted afterwards
    mask = (np.abs(m)[None] <= bw*(nn+1)+1)*(l[None] <= 2*(nn+1)+1)*(np.abs(m) < ny/3)[None]*(l < nz/3)[None]
    f = lambda q: F.rfft2(q, axes=(1, 2))*mask; g = lambda q: F.irfft2(q, s=(ny, nz), axes=(1, 2))
    def mul(p, q):                                                  # Cauchy product on the grid
        r = np.empty_like(p)
        for n in range(M+1): r[n] = np.einsum('kij,kij->ij', p[:n+1], q[n::-1])
        return r
    sh = lambda q: np.concatenate([np.zeros_like(q[:1]), q[:-1]])   # multiplication by kap
    th = np.zeros((M+1, ny, nz)); th[0] = -(1+a*np.cos(YY))*np.sin(Z); th = f(th)
    w = np.zeros_like(th); wb = np.zeros((M+1, ny, 1), complex)     # vorticity without its z-mean; z-mean of the cross velocity
    def rhs(w, th, wb):
        psi = np.zeros_like(w)
        for n in range(M+1): psi[n] = (w[n]-(m**2*psi[n-2] if n > 1 else 0))*li2
        W = -sh(1j*m*psi); W[:, :, :1] += wb; full = w.copy(); full[:, :, :1] += sh(1j*m*wb)
        Ug, Wg, tg, wg = g(1j*l*psi), g(W), g(th), g(full)
        dth = -sh(1j*m*f(mul(Ug, tg)))-1j*l*f(mul(Wg, tg))
        dw = -sh(1j*m*f(mul(Ug, wg)))-1j*l*f(mul(Wg, wg))+cd*sh(1j*m*th)+sd*1j*l*th; dw[:, :, 0] = 0
        dwb = -sh(1j*m*f(mul(Ug, Wg)))[:, :, :1]+cd*th[:, :, :1]; dwb[:, 0] = 0
        return dw, dth, dwb
    y = (w, th, wb); dt = 2/d/steps
    for i in range(steps):
        k1 = rhs(*y); k2 = rhs(*[u+dt/2*k for u, k in zip(y, k1)]); k3 = rhs(*[u+dt/2*k for u, k in zip(y, k2)]); k4 = rhs(*[u+dt*k for u, k in zip(y, k3)])
        y = tuple(u+dt/6*(p+2*q+2*r+s) for u, p, q, r, s in zip(y, k1, k2, k3, k4))
    c = np.abs(g(y[1])).max(axis=(1, 2))
    print(f"d={d} |theta_(n+1)|/|theta_n| for n=0..{M-1}:", " ".join("%.3g" % x for x in c[1:]/c[:-1]), "  (%.0f s)" % (time.time()-t0), flush=True)
if __name__ == "__main__": run(float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
