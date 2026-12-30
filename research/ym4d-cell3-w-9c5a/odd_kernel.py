"""Scalar lattice Green functions, directed faces and the cubic kernel."""
from itertools import combinations
import numpy as np

D = range(4)
pairs = list(combinations(D,2))
magnetic = [(0,1),(1,2),(2,0)]


def sh(x,d,t=1):
    return np.roll(x,-t,axis=d)


def grad(x,i):
    return sh(x,i)-x


def gradback(x,i):
    return sh(x,i,-1)-x


def curl(v):
    return np.stack([grad(v[j],i)-grad(v[i],j) for i,j in pairs])


def vface(G,i,j):
    v = np.zeros((4,)+G.shape)
    v[j] = gradback(G,i)
    v[i] = -gradback(G,j)
    return v


def cstar(x):
    v = np.zeros((4,)+x.shape[1:])
    for (i,j),f in zip(pairs,x):
        v[j] += gradback(f,i)
        v[i] -= gradback(f,j)
    return v


def boundary(v,i,j):
    return v[i],sh(v[j],i),-sh(v[i],j),-v[j]


def B(v,w):
    out = []
    for i,j in pairs:
        a,b = boundary(v,i,j),boundary(w,i,j)
        out.append(sum(a[k]*b[l]-a[l]*b[k] for k,l in pairs))
    return np.stack(out)


def L(v,F):
    out = np.zeros_like(v)
    for (i,j),f in zip(pairs,F):
        a = boundary(v,i,j)
        w = sum(a)
        out[i] += f*(a[0]-w)-sh(f*(w-2*a[3]-a[2]),j,-1)
        out[j] += sh(f*(2*a[0]+a[1]-w),i,-1)-f*(w-a[3])
    return out


def Green(n):
    h = 4*np.sin(np.pi*np.arange(n)/n)**2
    s = sum(h.reshape(tuple(n if i==d else 1 for d in D)) for i in D)
    s[(0,)*4] = np.inf
    return np.fft.ifftn(1/s).real,1/s


def source(n,d,t=0):
    f = np.zeros((6,)+(n,)*4)
    i,j = d
    q = pairs.index(tuple(sorted(d)))
    f[q,0,0,0,t] = 1 if i<j else -1
    return f


def response(n):
    a,b,c = magnetic
    G,Gq = Green(n)
    u = vface(G,*b)
    v = vface(G,*c)
    pu = source(n,b)-curl(u)
    pv = source(n,c)-curl(v)
    H = B(u,v)
    J = L(v,pu)-L(u,pv)-cstar(H)
    div = sum(gradback(J[i],i) for i in D)
    assert abs(div).max()<1e-13
    x = (np.arange(n)+n//2)%n-n//2
    def coord(i):
        return x.reshape(tuple(n if i==d else 1 for d in D))
    M = np.array([[np.sum(coord(i)*J[j]) for j in D] for i in D])
    tau = H+curl([np.fft.ifftn(np.fft.fftn(w)*Gq).real for w in J])
    r = curl(vface(G,*a))
    return M,tau,r,J


def triple(n,times):
    G,_ = Green(n)
    v = [vface(sh(G,3,-t),*a) for a,t in zip(magnetic,times)]
    psi = [source(n,a,t)-curl(f) for a,t,f in zip(magnetic,times,v)]
    return np.array([np.sum(psi[j]*B(v[(j+1)%3],v[(j+2)%3])) for j in range(3)])
