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
