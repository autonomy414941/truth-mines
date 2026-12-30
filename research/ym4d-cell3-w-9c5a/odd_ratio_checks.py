"""Finite-torus magnetic ratio, harmonic projectors and alias checks."""
from itertools import product,permutations
import numpy as np
from odd_kernel import pairs
from valley_checks import cof

mag = [0,3,1]  # 12,23,13. Reverse the last plane in the triple.
ori = np.array([1,1,-1])


def block(D):
    return D[np.ix_(mag,mag)]*np.outer(ori,ori)


def wedge(x):
    A = np.zeros((6,4),dtype=x.dtype)
    for q,(i,j) in enumerate(pairs):
        A[q,j] = x[i]
        A[q,i] = -x[j]
    return A


def formula(D,N):
    M = block(D)
    e = 6*np.sum(D*D)+4*D.trace()/N+12/N**2
    q = 6*np.linalg.det(M)+(2/N)*cof(M).trace()+(5/(12*N**2))*M.trace()
    mixed = np.sqrt(np.pi/8)*N**(-1.5)*(3/N+2*M.trace())
    return q,e,mixed


def exact_sphere():
    # Spherical fourth moments reproduced on axes and cube corners.
    nodes = [(x,1/12) for x in np.eye(4)]
    nodes += [(np.array(x)*.5,1/24) for x in product([-1,1],repeat=4)]
    rng = np.random.default_rng(9291)
    for _ in range(4):
        D = rng.normal(size=(6,6))
        N = .7
        q = e = 0.
        M = block(D)
        for v,w in nodes:
            A = wedge(v)
            P = A@A.T
            assert abs(P@P-P).max()<1.e-14 and abs(P.trace()-3)<1e-14
            C = D+P/N
            H = block(C)
            e += w*(4*np.sum(C*C)+2*np.sum(D*D))
            for a,b in product(permutations(range(3)),repeat=2):
                sign = np.linalg.det(np.eye(3)[list(a)])*np.linalg.det(np.eye(3)[list(b)])
                q += w*sign*H[a[0],b[0]]*H[a[1],b[1]]*M[a[2],b[2]]
        f,g,_ = formula(D,N)
        assert max(abs(f-q),abs(g-e))<1e-11
    print("conditional Wick contractions on an exact spherical design passed")


def shifted(m,R,omega,times):
    """One diagonal and the 3 x 3 magnetic block from bare Fourier sums."""
    n = m*R
    p = [2*np.pi*np.fft.fftfreq(n).reshape(tuple(n if j==i else 1 for i in range(4)))
         for j in range(4)]
    z = [np.exp(1j*(p[i]+omega[i]/n)) for i in range(4)]
    h = [w-1 for w in z]
    b = [sum(w**k for k in range(m)) for w in z]
    s = sum(abs(x)**2 for x in h)
    s[(0,)*4] = np.inf
    h2 = np.ones_like(s)
    for l in b:
        h2 *= (abs(l)/m)**4
    out = np.zeros((len(times),3,3),dtype=complex)
    for i,x in enumerate(mag):
        a1,b1 = pairs[x]
        for j,y in enumerate(mag):
            a2,b2 = pairs[y]
            f = ((b1==b2)*h[a1]*h[a2].conj()-(b1==a2)*h[a1]*h[b2].conj()
                 -(a1==b2)*h[b1]*h[a2].conj()+(a1==a2)*h[b1]*h[b2].conj())
            f *= b[a1]*b[b1]*np.conj(b[a2]*b[b2])
            vals = (f*h2/s).mean(axis=(0,1,2))
            out[:,i,j] = np.fft.ifft(vals)[np.array(times)*m]*ori[i]*ori[j]
    return out


def continuum(u,k=28):
    a = np.arange(-k,k+1)
    q = 2*np.pi*np.linalg.norm(np.stack(np.meshgrid(a,a,a)),axis=0)
    q = q[q!=0]
    return np.sum(q*(np.exp(-u*q)+np.exp(-(1-u)*q))/(1-np.exp(-q)))/3


def axial(a):
    D = np.diag([a if j<3 else -1-a for i,j in pairs])
    q,e,mix = formula(D,1.)
    assert abs(q-(6*a**3+6*a*a+1.25*a))<1e-13*q
    assert abs(e-18*(a*a+(1+a)**2))<1e-10
    return mix/np.sqrt(q*e)


def raw(R,t):
    """Periodic bare diagonal MM at a nonzero temporal shift, no zero mode."""
    n = R
    s = 4*np.sin(np.pi*np.arange(n)/n)**2
    y,z = np.meshgrid(s,s,indexing='ij')
    out = 0.
    for i,x in enumerate(s):
        u = x+y+z
        if i==0:
            u[0,0] = 1.
        h = 2*np.arcsinh(np.sqrt(u)/2)
        s0 = (np.exp(-t*h)+np.exp(-(n-t)*h))/(-np.expm1(-n*h))
        out += np.sum((x+y)*s0/(2*np.sinh(h)))
    return out*n


def spectral():
    ww = np.array([1.6,-1.2,2.1,2.8])
    for R,m in [(8,1),(12,1),(16,1),(8,2),(12,2),(8,4)]:
        t = np.arange(R//2+1)
        q = shifted(m,R,np.zeros(4),t)
        assert abs(q.imag).max()<1e-12
        eig = np.linalg.eigvalsh(q.real)*((1+t)**4)[:,None]
        if m==1:
            assert abs(q[-1,0,0].real*R**4-raw(R,R//2))<1e-10
        wd = shifted(m,R,ww,[0,R//2])
        diff = np.max(abs(wd-q[[0,-1]]),axis=(1,2))*R**4
        assert np.max(diff)<10
        assert np.min(eig)>.018 and np.max(eig)<4
        print("R, m, scaled eig bounds, R^4 shift discrepancy",
              R,m,eig.min(),eig.max(),diff)
    for u in [.25,.375,.5]:
        x = continuum(u)
        estimates = [raw(R,int(u*R)) for R in [16,32,64,128]]
        print("u, R^4 D_MM, target, normalized ratio coefficient",u,estimates,x,axial(x))
        err = abs(np.array(estimates)/x-1)
        assert err[-1]<.015 and np.all(np.diff(err)<0)


if __name__=="__main__":
    exact_sphere()
    spectral()
