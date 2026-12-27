"""Critical scalar. Finite-product experiment, no saturation certificate."""
from loc15 import run_gp
import numpy as np
from scipy.linalg import eigh
from scipy.special import gamma,ellipj,ellipk
def real(n,t,N=128):
    R=1/6
    k=4*R/(1+2*R)
    length=2*ellipk(k)/np.sqrt(1+2*R)
    freq=np.fft.fftfreq(N,1/N)*(2*np.pi/length); x=np.arange(N)*length/N
    s=np.pi/4+ellipj(2*np.sqrt(1+2*R)*x,k)[3]/2
    F=1-2*R*np.cos(4*s)
    V=(1-4*R**2)*(1-1/F)/4
    D2=np.fft.ifft(np.fft.fft(np.eye(N))*(-freq**2)).real
    H=D2+16*t*(1-t)*np.diag(V)
    p=eigh(H,subset_by_index=[N-1,N-1])[1][:,0]
    M=np.sum(p*F**(t/2))/np.sum(p*F**((1-t)/2))
    G=lambda t:gamma(t/2)*np.pi**(-t/2)
    c=(1.5*n)**(.5-t)
    return M*np.pi**(1-2*t)*gamma(t)/gamma(1-t)/c*G(t)/G(1-t)
def normalized_ps(q,a,t,bad):
    Y=q**t;R=q/Y;S=Y+R; C=(1+q)**2-a*S; D=S-a
    B=(C+np.sqrt(C*C-4*q*D*D))/2
    U=B*(1-D/B*R)**2/((1-a*Y+q*Y**2)*(1-q*Y**2)**2)
    return np.where(bad,((1+Y)*(1-R)/(1-q*Y*Y))**2,U)
def data(n,B,ts):
    lines=run_gp('''default(realprecision,34);
n=%s; E=ellinit([0,0,0,-n^2,0]); r=ellanalyticrank(E); d=r[2]/r[1]!; M=ellheightmatrix(E,ellsaturation(E,ellrank(E)[4],50)); reg=matdet(M); T=elltors(E)[1];
print(r[1]," ",T^2/reg," ",d/reg/ellbsd(E)," ",E.omega[1]*2*ellglobalred(E)[3]/d);
forprime(p=2,%s,print1(p," ",ellap(E,p)," "));print();
ts=%s;
for(i=1,#ts,t=ts[i]*1.;print(zeta(2*t)^2/(lfun(E,1+t)*zeta(1+2*t)^2)))
'''%(n,B,ts)).splitlines()
    r,coef,sha,pred=map(float,lines[0].split())
    p,ap=np.fromstring(lines[1],sep=' ').reshape((-1,2)).T
    q=1/p;a=ap*q;bad=n%p==0
    u0=normalized_ps(q,a,0,bad)
    assert np.max(abs(u0-np.where(bad,4,1)))<1e-10
    print(n,r,coef,sha,pred)
    for t,scalar in zip(ts,lines[2:]):
        U=normalized_ps(q,a,t,bad)
        D=real(n,t)*float(scalar.replace(' ',''))*np.prod(U)*t**r
        print(' t %.5g  t^r D %.10g  lattice/analytic %.8g  relative tail %.3g'
                %(t,D,coef/D,np.prod(U[p>B/2])-1))
if __name__=='__main__':
    for n in (2,34,3026):
        data(n,30000,[.107,.0401,.01,.002,.0002,.00001])
