"""Linear stability of a smooth SQG filament with a flat plateau at its critical layer.
Periodic in y (period 2pi). u=(-phi_y, phi_x), phi=Lambda^{-1}theta. Shear theta0=f(y), U=-phi0'.
Modes e^{iq(x-ct)}: (U-c)th + f' Lambda_q^{-1} th = 0.  Predicts: regular threshold c^2 ~ C (q-q_c)."""
import numpy as np, sys
def setup(N, w, edge):
    y = 2*np.pi*np.arange(N)/N - np.pi
    def bump(s):
        s = np.clip(s,0,1); a = np.where(s>0,np.exp(-1/np.maximum(s,1e-9)),0.); b = np.where(s<1,np.exp(-1/np.maximum(1-s,1e-9)),0.)
        return a/(a+b)
    f = 1 - bump((np.abs(y)-w)/edge); f -= f.mean()
    l = np.fft.fftfreq(N,1/N); fh = np.fft.fft(f)
    al = np.abs(l); inv = np.where(al>0,1/np.maximum(al,1),0)
    U = -np.real(np.fft.ifft(1j*l*inv*fh)); fp = np.real(np.fft.ifft(1j*l*fh))
    return y,l,f,U,fp
def eig(q, l, U, fp):
    N = len(U); D = np.fft.fft(np.eye(N),axis=0); Di = np.conj(D.T)/N
    G = np.real(Di @ ((1/np.sqrt(q*q+l*l))[:,None]*D))
    return np.linalg.eigvals(np.diag(U) + fp[:,None]*G)
N = 384; w, edge = 0.35, 0.35
y,l,f,U,fp = setup(N,w,edge)
i0 = np.argmin(np.abs(y)); shear = np.real((U[(i0+1)%N]-U[i0-1])/(y[1]-y[0])/2)
Gmax = np.max(np.abs(fp))
print(f"plateau |y|<{w}, edges width {edge}; max|f'|={Gmax:.3f}, U'(0)={shear:.4f}, |f'| on plateau={np.max(np.abs(fp[np.abs(y)<w*0.95])):.1e}")
def rate(q): return q*np.max(eig(q,l,U,fp).imag)
qs = np.array([0.05,0.1,0.2,0.3,0.5,0.7,0.9,1.1,1.3,1.5,1.7,1.9,2.1,2.3])
r = np.array([rate(q) for q in qs])
for q,s in zip(qs,r): print(f"  q={q:5.2f}  growth q*Im c = {s:.5f}")
un = qs[r>1e-3]; lo = un.max(); hi = qs[qs>lo].min()
for _ in range(16):
    m = (lo+hi)/2
    if rate(m)>2e-3: lo=m
    else: hi=m
qc = (lo+hi)/2; print(f"threshold q_c ~ {qc:.4f}")
for d in [0.16,0.08,0.04,0.02,0.01]:
    ci = rate(qc-d)/(qc-d); print(f"  q_c-q={d:5.2f}  Im c={ci:.5f}  (Im c)^2/(q_c-q)={ci*ci/d:.4f}")
