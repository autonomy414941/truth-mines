# One full stage, forward from explicit data: theta(0) = -sin z + eps cos(R y), u(0) = 0, buoyancy (-sin d, cos d).
# Coordinates follow the layer's own shear: s = R (y - P(z,t)), P = sin(d) sin(z) t^2/2, so the wave stays cos(s)*envelope(z).
import numpy as np, sys, time
from scipy import fft as F
from scipy.integrate import solve_ivp
def reduced(d, z, T):                               # amplitude equation of the wave at each z (R = infinity), theta(0) = 1
    c = np.cos(z); n = len(z)
    def f(t, y):
        Pz = np.sin(d)*c*t*t/2; return np.concatenate([(np.cos(d)-np.sin(d)*Pz)*y[n:], c*y[:n]/(1+Pz**2)])
    r = solve_ivp(f, (0, T[-1]), np.concatenate([np.zeros(n), np.ones(n)]), t_eval=T, rtol=1e-9, atol=1e-12); return r.y[n:]
def run(d, R, G, tend, dt=0.02, ns=16):
    t0 = time.time(); sd, cd = np.sin(d), np.cos(d); Pmax = sd*tend**2/2
    nz = int(2**np.ceil(np.log2(2*(3*R*Pmax+64)))); z = 2*np.pi*np.arange(nz)/nz; s = 2*np.pi*np.arange(ns)/ns
    n = np.arange(ns//2+1)[:, None]; l = np.fft.fftfreq(nz, 1/nz)[None, :]; nmax = ns//3
    keep = (n <= nmax)*1.0; lz = np.abs(l) < nz/3
    D = lambda q: F.ifft(1j*l*F.fft(q, axis=1)*lz, axis=1)       # d/dz of the harmonics in s
    up = lambda q: F.irfft(q, n=ns, axis=0); dn = lambda q: F.rfft(q, axis=0)*keep
    ks = [tend*x for x in (0.5, 0.75, 1.0)]; B = reduced(d, z, np.array(ks))
    eps = G/(R*np.sqrt(1+Pmax**2)*abs(B[0, -1]))
    S0 = np.sin(z)[None, :]; C0 = np.cos(z)[None, :]
    th = np.zeros((ns//2+1, nz), complex); th[0] = -ns*np.sin(z); th[1] = ns*eps/2; w = np.zeros_like(th)   # w: vorticity minus -U_0'
    def rhs(t, w, th):
        P, Pz = sd*S0*t*t/2, sd*C0*t*t/2; e = np.exp(1j*n*R*P)
        k2 = (n*R)**2+l**2; psi = F.fft(w*np.conj(e), axis=1)
        psi = F.ifft(np.where(k2 > 0, psi/np.where(k2 > 0, k2, 1), 0), axis=1)*e
        ps, pz = up(1j*n*R*psi), up(D(psi)); adv = lambda q: dn(pz*up(1j*n*R*q)-ps*up(D(q)))
        w0z = np.zeros_like(w); w0z[0] = ns*sd*t*S0[0]             # full vorticity = w - U_0' with U_0 = sd t sin z
        full_z = D(w)+w0z; advw = dn(pz*up(1j*n*R*w)-ps*up(full_z))
        th1 = th.copy(); th1[0] = th[0]+ns*S0[0]                   # torque of the laminar layer is already in U_0
        return -advw+cd*1j*n*R*th+sd*(D(th1)-1j*n*R*Pz*th), -adv(th)
    t, m = 0.0, int(round(tend/dt)); marks = {int(round(k/dt)): i for i, k in enumerate(ks)}
    print(f"d={d} R={R} nz={nz} eps={eps:.2e}, growth of theta amplitude {abs(B[0,-1]):.3g}, target gradient {G}")
    for i in range(m+1):
        if i in marks:
            b = B[:, marks[i]]*eps; a = 2*th[1]/ns; Pz = sd*np.cos(z)*t*t/2; g = R*np.sqrt(1+Pz[0]**2)*abs(a[0])
            print(f"  t={t:5.2f} wave gradient at z=0: {g:7.3f}  rel. error of envelope {np.max(np.abs(a-b))/np.max(np.abs(b)):.2e}"
                  f"  mean change {np.max(np.abs(th[0]/ns+np.sin(z))):.2e}  2nd harmonic/1st {np.max(np.abs(th[2]))/np.max(np.abs(th[1])):.2e}")
        if i == m: break
        a1 = rhs(t, w, th); a2 = rhs(t+dt/2, w+dt/2*a1[0], th+dt/2*a1[1]); a3 = rhs(t+dt/2, w+dt/2*a2[0], th+dt/2*a2[1]); a4 = rhs(t+dt, w+dt*a3[0], th+dt*a3[1])
        w = w+dt/6*(a1[0]+2*a2[0]+2*a3[0]+a4[0]); th = th+dt/6*(a1[1]+2*a2[1]+2*a3[1]+a4[1]); t += dt
        if not np.isfinite(th[1, 0]): print("  blew up numerically at t=%.2f" % t); break
    print("  (%.0f s)" % (time.time()-t0)); sys.stdout.flush()
d, tend, G = float(sys.argv[1]), float(sys.argv[2])/float(sys.argv[1]), float(sys.argv[3])
for R in map(float, sys.argv[4:]): run(d, R, G, tend)
