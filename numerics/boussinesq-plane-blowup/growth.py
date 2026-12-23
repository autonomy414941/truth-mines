# Linear growth over one stage (t from 0 to 2/d) of perturbations e^{i kappa y} of a layer
# Theta = -sin z, U = -d t sin z, buoyancy direction (sin d, cos d) in (along, across) axes.
import numpy as np, sys
from multiprocessing import Pool
from scipy.integrate import solve_ivp
def layer(args):
    d, kap = args
    M = int(2.6*kap/d + 48); n = 2*M
    n = int(2**np.ceil(np.log2(3*M)))
    z = 2*np.pi*np.arange(n)/n
    m = np.fft.fftfreq(n, 1.0/n); keep = np.abs(m) <= n//3
    lap = -(m**2 + kap**2)
    s, c = np.sin(z), np.cos(z); sd, cd = np.sin(d), np.cos(d)
    rng = np.random.default_rng(1)
    damp = np.exp(-(m/6.0)**2)
    w = (rng.normal(size=n)+1j*rng.normal(size=n))*damp*keep
    e = (rng.normal(size=n)+1j*rng.normal(size=n))*damp*keep
    def rhs(t, w, e):
        a = sd*t                       # U = -a sin z, U_zz = a sin z
        wz = np.fft.ifft(w); ez = np.fft.ifft(e); un = np.fft.ifft(1j*kap*w/lap)
        dw = np.fft.fft(1j*kap*a*s*wz + un*a*s)*keep + cd*1j*kap*e - sd*1j*m*e
        de = np.fft.fft(1j*kap*a*s*ez + un*c)*keep       # -u_n Theta' = u_n cos z
        return dw, de
    en = lambda w, e: np.sum(np.abs(w)**2/(-lap)) + np.sum(np.abs(e)**2)
    T = 2/d; dt = min(0.05, 1.2/(2*kap+1)); steps = int(np.ceil(T/dt)); dt = T/steps
    E0 = en(w, e); logs = 0.0; best = 0.0; t = 0.0
    for i in range(steps):
        k1 = rhs(t, w, e); k2 = rhs(t+dt/2, w+dt/2*k1[0], e+dt/2*k1[1])
        k3 = rhs(t+dt/2, w+dt/2*k2[0], e+dt/2*k2[1]); k4 = rhs(t+dt, w+dt*k3[0], e+dt*k3[1])
        w = w+dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); e = e+dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); t += dt
        if i % 20 == 0:
            q = en(w, e); r = np.sqrt(q); w, e = w/r, e/r; logs += np.log(r); best = max(best, logs-0.5*np.log(E0))
    return d, kap, best
def wave(d):   # plane wave in the affine core: phase gradient (1, -g^2/2d), exact amplitude equations
    f = lambda g, y: [ (1-g*g/2)*y[1]/d, y[0]/d/(1+(g*g/(2*d)-d)**2) ]   # vorticity, density
    s = solve_ivp(f, (0, 2), [1, 1], rtol=1e-9, atol=1e-12, max_step=0.002)
    return d, np.log(np.max(np.abs(s.y[1])))
if __name__ == "__main__":
    ds = [0.04, 0.02, 0.01]; ks = [0.0003, 0.003, 0.03, 0.1, 0.3, 1.0, 3.0]
    with Pool(2) as p: out = p.map(layer, [(d, k) for d in ds for k in ks][::-1], chunksize=1)
    res = {(d, k): v for d, k, v in out}
    print("log of max growth over one stage; rows tilt d, columns kappa (units of layer wavenumber)")
    print("    d   " + "".join(f"{k:>9g}" for k in ks) + "   | useful wave")
    for d in ds: print(f"{d:7.3f} " + "".join(f"{res[d,k]:9.2f}" for k in ks) + f"   | {wave(d)[1]:7.2f}")
    print("kappa=1 column times d:", [round(res[d,1.0]*d, 3) for d in ds], " useful wave times sqrt d:", [round(wave(d)[1]*d**.5, 3) for d in ds])
