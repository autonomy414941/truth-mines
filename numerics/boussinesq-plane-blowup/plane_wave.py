# Nonlinear 2D Boussinesq on a sheared periodic cell against the Lagrangian amplitude equation
#   (|m|^2 S')' = (m.e2) (vt(phi) + A S),  m = K^perp + shear part,  X = F a + S(t,phi) m / N.
# Background: Theta = -A z (z across the layer, tilt d), along-layer shear U = -(A d t) z.
# Field = background + profile(t, phi) with phi = k(t).x, arbitrary large amplitude.
import numpy as np
from scipy.integrate import solve_ivp
A = 1.0
def check(d, amp, kdir):
    nu = np.array([np.sin(d), np.cos(d)]); tau = np.array([np.cos(d), -np.sin(d)])   # tau.e2 = -sin d
    e2 = np.array([0., 1.]); J = lambda v: np.array([-v[1], v[0]])
    n = 256; ph = 2*np.pi*np.arange(n)/n; w = np.fft.fftfreq(n, 1/n)
    D = lambda f: np.real(np.fft.ifft(1j*w*np.fft.fft(f)))
    acc = -A*(tau@e2)                       # along-layer acceleration of the background, times z
    K = np.array(kdir, float); K /= np.linalg.norm(K)
    # Eulerian side: phase k' = -(grad u)^T k, vorticity om(phi), density th(phi) (N = 1 after scaling)
    def eul(t, y):
        k = y[:2]; om = y[2:2+n]; th = y[2+n:]
        a = acc*t                           # background velocity a z tau
        kd = -a*(k@tau)*nu
        psi = np.zeros(n, complex); f = np.fft.fft(om); psi[1:] = -f[1:]/(w[1:]**2); psi = np.real(np.fft.ifft(psi))/(k@k)
        v = D(psi)                          # wave velocity = v J(k)
        omd = k[0]*D(th)                    # torque: d_1 theta; no self advection since J(k).k = 0
        thd = -v*(J(k)@(-A*nu))             # advection of the background density
        return np.concatenate([kd, omd, thd])
    th0 = amp*(np.cos(ph)+0.4*np.sin(2*ph)); T = 1.6/np.sqrt(d)
    r = solve_ivp(eul, (0, T), np.concatenate([K, np.zeros(n), th0]), rtol=1e-10, atol=1e-13)
    kE, omE, thE = r.y[:2, -1], r.y[2:2+n, -1], r.y[2+n:, -1]
    # Lagrangian side
    Kp = J(K)
    m = lambda t: Kp + 0.5*acc*t*t*(nu@Kp)*tau
    def lag(t, y):
        S, P = y[:n], y[n:]; mm = m(t)
        return np.concatenate([P/(mm@mm), (mm@e2)*(th0 + A*(nu@Kp)*S)])
    q = solve_ivp(lag, (0, T), np.zeros(2*n), rtol=1e-10, atol=1e-13); S = q.y[:n, -1]
    thL = th0 + A*(nu@Kp)*S                 # Eulerian density perturbation of the displaced fluid
    return np.max(np.abs(thE-thL))/np.max(np.abs(thE)), np.max(np.abs(thE))/np.max(np.abs(th0)), np.linalg.norm(J(kE)-m(T))
for d in (0.1, 0.03):
    for amp in (1e-6, 5.0):
        for kd in ([1, 0], [1, 0.5]): print(f"d={d} amp={amp:g} K={kd}: rel. error %.1e, growth %.3g, |J k - m| %.1e" % check(d, amp, kd))
