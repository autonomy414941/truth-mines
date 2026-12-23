"""Linear SQG perturbations of a filament f(Y), Y=y e^{s t}, thinned by a uniform strain (s x,-s y).
th_t = -i q(t) [U th + f' (r(t)^2+l^2)^{-1/2} th],  q=r0 e^{-s t}, r=q/k=r0 e^{-2 s t}  (filament amplitude 1, k(0)=1).
Quasi-static prediction for the growth exponent: sqrt(r0)/(2 s) * I,  I=int_0^{q_c} r^{-1/2} Im c(r) dr."""
import numpy as np
from strip_linear_core import setup, eig
N=192; y,l,f,U,fp=setup(N,0.35,0.35); qc=1.4176
u=np.linspace(0,np.sqrt(qc),70)[1:-1]            # r=u^2, r^{-1/2}dr=2du
I=np.trapezoid([2*np.max(eig(v*v,l,U,fp).imag) for v in u],u) if hasattr(np,'trapezoid') else np.trapz([2*np.max(eig(v*v,l,U,fp).imag) for v in u],u)
print(f"I = {I:.4f}")
rng=np.random.default_rng(0)
def run(s,r0):
    th=np.zeros(N,complex)
    for m in range(1,7): th+=(rng.normal()+1j*rng.normal())*np.exp(1j*m*y)/m**2
    th/=np.linalg.norm(th); t=0.; T=np.log(r0/0.01)/(2*s); best=0.; Umax=np.max(np.abs(U))+np.max(np.abs(fp))*0.3
    def F(t,v):
        q=r0*np.exp(-s*t); r=r0*np.exp(-2*s*t)
        return -1j*q*(U*v+fp*np.fft.ifft(np.fft.fft(v)/np.sqrt(r*r+l*l)))
    while t<T:
        dt=min(0.5/(r0*np.exp(-s*t)*Umax),0.05/s,T-t+1e-12)
        k1=F(t,th);k2=F(t+dt/2,th+dt/2*k1);k3=F(t+dt/2,th+dt/2*k2);k4=F(t+dt,th+dt*k3)
        th=th+dt/6*(k1+2*k2+2*k3+k4); t+=dt; best=max(best,np.log(np.linalg.norm(th)))
    return best
print("strain s    r0    measured exponent   quasi-static sqrt(r0) I/(2s)")
for s in (0.05,0.2,0.4):
    for r0 in (4.,16.,64.,256.):
        print(f"  {s:4.2f}   {r0:6.0f}     {run(s,r0):8.2f}            {np.sqrt(r0)*I/(2*s):8.2f}")
