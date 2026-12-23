"""Full nonlinear SQG: plateau filament + small unstable mode. Tracks deformation F at the origin (a stagnation
point by evenness), F'=grad u(0,t)F, and the size of the perturbation. No sub-filament feedback, no dissipation.
|F e_x| is the factor by which the cross gradient of a thin sub-filament lying along x is amplified; it is 1 for pure shear.
usage: saddle_dns.py  q_c-q  b0  T  Ny  Nx  dt"""
import numpy as np, sys
def bump(s):
    s=np.clip(s,0,1); a=np.where(s>0,np.exp(-1/np.maximum(s,1e-9)),0.); b=np.where(s<1,np.exp(-1/np.maximum(1-s,1e-9)),0.); return a/(a+b)
dq=float(sys.argv[1]); b0=float(sys.argv[2]); Tend=float(sys.argv[3]); Ny=int(sys.argv[4]); Nx=int(sys.argv[5]); dt=float(sys.argv[6])
qc=1.4176; q=qc-dq; w=0.35; edge=0.35
y=2*np.pi*np.arange(Ny)/Ny-np.pi; x=(2*np.pi/q)*np.arange(Nx)/Nx-np.pi/q
f=1-bump((np.abs(y)-w)/edge); f-=f.mean()
l=np.fft.fftfreq(Ny,1/Ny); al=np.abs(l); inv=np.where(al>0,1/np.maximum(al,1),0); fh=np.fft.fft(f)
U=-np.real(np.fft.ifft(1j*l*inv*fh)); fp=np.real(np.fft.ifft(1j*l*fh))
D=np.fft.fft(np.eye(Ny),axis=0); G=np.real(np.conj(D.T)/Ny@((1/np.sqrt(q*q+l*l))[:,None]*D))
ev,V=np.linalg.eig(np.diag(U)+fp[:,None]*G); j=np.argmax(ev.imag); mu=q*ev[j].imag; v=V[:,j]
# phase so that the mode is even under (x,y)->(-x,-y)
idx=(-np.arange(Ny))%Ny; vr=v[idx]; ph=np.vdot(np.conj(vr),v); v=v*np.exp(-0.5j*np.angle(ph)); v/=np.max(np.abs(v))
mode=np.real(v[:,None]*np.exp(1j*q*x)[None,:]); mode=0.5*(mode+mode[np.ix_(idx,(-np.arange(Nx))%Nx)])
kx=q*np.fft.rfftfreq(Nx,1/Nx)[None,:]; ky=l[:,None]; K=np.sqrt(kx**2+ky**2); Ki=np.where(K>0,1/np.where(K>0,K,1),0)
mask=((np.abs(ky)<Ny/3)&(kx/q<Nx/3)).astype(float)
wt=np.full(kx.shape,2.0); wt[0,0]=1.0
if Nx%2==0: wt[0,-1]=1.0
ox=np.exp(1j*kx*np.pi/q)*np.exp(1j*ky*np.pi)  # evaluation at the origin (grid starts at -pi/q,-pi)
def grad0(h):
    P=h*Ki; e=lambda m: np.real(np.sum(wt*m*P*ox))/(Nx*Ny)
    pxy=e(-kx*ky); return np.array([[-pxy,-e(-ky*ky)],[e(-kx*kx),pxy]])
def rhs(h):
    P=h*Ki; ux=np.fft.irfft2(-1j*ky*P,s=(Ny,Nx)); uy=np.fft.irfft2(1j*kx*P,s=(Ny,Nx))
    return -mask*np.fft.rfft2(ux*np.fft.irfft2(1j*kx*h,s=(Ny,Nx))+uy*np.fft.irfft2(1j*ky*h,s=(Ny,Nx)))
base=f[:,None]*np.ones(Nx)
A=grad0(np.fft.rfft2(mode)); sgn=1.0 if A[1,0]*grad0(np.fft.rfft2(base))[0,1]>0 else -1.0
h=mask*np.fft.rfft2(base+sgn*b0*mode); F=np.eye(2); t=0.0; n=int(round(Tend/dt)); out=[]; Lp=[]
g0=np.max(np.abs(fp))
for s in range(n+1):
    if s%max(1,n//12)==0:
        th=np.fft.irfft2(h,s=(Ny,Nx)); mean=th.mean(axis=1,keepdims=True); A=grad0(h)
        gmax=np.max(np.hypot(np.fft.irfft2(1j*kx*h,s=(Ny,Nx)),np.fft.irfft2(1j*ky*h,s=(Ny,Nx))))
        out.append((t,np.max(np.abs(th-mean)),np.linalg.norm(F[:,0]),np.linalg.norm(F,2),-np.linalg.det(A),gmax/g0,np.max(np.abs(th)),np.sum(np.abs(h[np.abs(l)>Ny/4]))/np.sum(np.abs(h))))
    k1=rhs(h);k2=rhs(h+dt/2*k1);k3=rhs(h+dt/2*k2);k4=rhs(h+dt*k3); hm=h+dt/2*k1
    A0=grad0(h);Am=grad0(hm);hn=h+dt/6*(k1+2*k2+2*k3+k4);A1=grad0(hn)
    f1=A0@F;f2=Am@(F+dt/2*f1);f3=Am@(F+dt/2*f2);f4=A1@(F+dt*f3);F=F+dt/6*(f1+2*f2+2*f3+f4)
    h=hn;t+=dt
print(f"q_c-q={dq}, b0={b0}, linear growth rate={mu:.4f}, shear U'(0)={-grad0(np.fft.rfft2(base))[0,1]:.4f}, grid {Ny}x{Nx}, dt={dt}")
print("    t    |pert|_inf   |F e_x|      |F|       -det A   |grad|/|f'|  |theta|_inf  tail")
for r in out: print("%6.1f  %9.5f  %9.2f  %9.2f  %8.5f  %8.3f   %8.4f   %.1e"%r)
