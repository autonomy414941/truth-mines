"""Local and path-color checks for odd.md. All arrays have color last."""
from itertools import combinations
import numpy as np

axes = range(4)
pairs = list(combinations(axes, 2))
cubes = list(combinations(axes, 3))


def sh(a, i, k=1):
    return np.roll(a, -k, axis=i)


def differential(a, source, target, adjoint=False):
    if adjoint:
        out = np.zeros((len(source),) + a.shape[1:])
    else:
        out = np.zeros((len(target),) + a.shape[1:])
    for b, indices in enumerate(target):
        for n, i in enumerate(indices):
            e = source.index(indices[:n] + indices[n+1:])
            if adjoint:
                out[e] += (-1)**n * (sh(a[b], i, -1) - a[b])
            else:
                out[b] += (-1)**n * (sh(a[e], i) - a[e])
    return out


def d(v):
    return differential(v, [(i,) for i in axes], pairs)


def delta(f):
    return differential(f, [(i,) for i in axes], pairs, True)


def d2(f):
    return differential(f, pairs, cubes)


def delta2(w):
    return differential(w, pairs, cubes, True)


def green(a):
    n = a.shape[1]
    h = 4 * np.sin(np.pi * np.arange(n) / n)**2
    h = sum(h.reshape(tuple(n if j == i else 1 for j in axes)) for i in axes)
    h[(0,)*4] = np.inf
    return np.fft.ifftn(np.fft.fftn(a, axes=(1,2,3,4)) / h[...,None],
                        axes=(1,2,3,4)).real


def signed(a,i,j):
    return [a[i], sh(a[j],i), -sh(a[i],j), -a[j]]


def quadratic(a):
    out = []
    for i,j in pairs:
        x = signed(a,i,j)
        out.append(sum(np.cross(x[l],x[r]) for l,r in pairs))
    return np.stack(out)


def linear(a,v):
    return d(np.cross(v,a)) + quadratic(a+v)-quadratic(a)-quadratic(v)


def bracket(x,y):
    return 2*np.cross(x,y)


def cube_term(a,F):
    """Coefficient paired with w in the order-g Bianchi identity."""
    out = []
    for triple in cubes:
        f = np.zeros_like(F[0])
        for l in range(3):
            i,j,k = triple[l:] + triple[:l]
            p = (1 if j<k else -1)*F[pairs.index(tuple(sorted((j,k))))]
            r = a[k] + sh(a[j],k)
            f += np.cross(a[i],sh(p,i)) + np.cross(sh(p,i),sh(r,i))
            f -= np.cross(p,r+sh(sh(a[i],j),k))
        out.append(f)
    return np.stack(out)


def dot(x,y):
    return np.sum(x*y)


def quat(a):
    theta = np.linalg.norm(a,axis=-1,keepdims=True)
    return np.concatenate([np.cos(theta),np.sinc(theta/np.pi)*a],axis=-1)


def mul(x,y):
    r,s = x[...,:1],y[...,:1]
    v,w = x[...,1:],y[...,1:]
    a = r*s-(v*w).sum(axis=-1,keepdims=True)
    return np.concatenate([a,r*w+s*v+np.cross(v,w)],axis=-1)


def faces(x):
    f = []
    for i,j in pairs:
        p = mul(x[i],sh(x[j],i))
        q = mul(x[j],sh(x[i],j))
        f.append(mul(p,q*[1,-1,-1,-1])[...,1:])
    return np.stack(f)


def run():
    rng = np.random.default_rng(917)
    n = 4
    phi = rng.normal(size=(6,)+(n,)*4+(3,))
    phi -= phi.mean(axis=(1,2,3,4),keepdims=True)
    u = delta(green(phi))
    w = d2(green(phi))
    r,psi = d(u),delta2(w)
    assert abs(phi-r-psi).max()<2e-14
    lam = rng.normal(size=u.shape[1:])
    h = np.stack([lam-sh(lam,i) for i in axes])
    assert abs(d(h)).max()<1e-14
    l = linear(h,u)
    assert abs(l-bracket(lam,r)+d(bracket(lam,u))).max()<1e-13
    a = rng.normal(size=u.shape)
    assert abs(d2(quadratic(a))+cube_term(a,d(a))).max()<1e-12

    # Left multiplication of stored links, with the inverse taken afterwards.
    def slope(g,t):
        return faces(mul(quat(g*t*u),quat(g*a)))/g

    residual = []
    for g in [.01,.005,.0025,.00125]:
        actual = (slope(g,.001)-slope(g,-.001))/.002
        residual.append(np.max(abs(actual-r-g*linear(a,u))))
    assert 3.9 < residual[-2]/residual[-1] < 4.1
    print("left differential, successive errors", residual)
    # Keeping only the linearized quadratic and dropping d(v x A) fails.
    assert abs(d(np.cross(u,a))).max()>1
    assert abs(dot(w,cube_term(h,r))-dot(r,bracket(lam,psi)))<1e-11
    def scalar(a,x):
        return dot(psi,linear(a,u))-dot(w,cube_term(a,r))+dot(phi,bracket(x,r))

    direct = dot(psi,quadratic(u))
    frame = dot(phi,bracket(lam,r))
    assert abs(frame)>1 and abs(direct)>1e-2
    assert abs(scalar(u+h,lam)/3-direct-frame)<1e-10
    assert abs(scalar(u,0*lam)/3-direct)<1e-10
    assert abs(scalar(u+h,0*lam)/3-direct)>1
    # Root 0 to x by consecutive coordinate runs. Check all telescopes.
    def paths(v):
        result = np.zeros_like(lam)
        for x in np.ndindex(lam.shape[:-1]):
            y = [0]*4
            for i in axes:
                for _ in range(x[i]):
                    result[x] += v[(i,)+tuple(y)]
                    y[i] += 1
        return result
    assert abs(paths(h)+lam-lam[0,0,0,0]).max()<1e-14
    assert abs(dot(phi,bracket(paths(u+h),r))+frame
               -dot(phi,bracket(paths(u),r)))<1e-10
    # Independent Wick contraction from the action and measured leaves.
    # The trilinear term in S = <dA,T(A,A)> changes a local contact to psi.
    leaf, action = dot(phi,quadratic(u)), -dot(r,quadratic(u))
    assert abs(leaf+action-direct)<1e-10 and abs(action)>.1
    # Construct a coexact probe. Its cubic contraction vanishes identically.
    assert np.linalg.norm(delta(green(psi)))<1e-12
    print("leaf, action, sum, uncancelled frame", leaf, action, direct, frame)

    # Polarization and the determinant evaluated on three time-separated
    # magnetic plaquettes. The axial path integrals vanish for the u's.
    v = np.zeros_like(phi)
    for col,(i,j) in enumerate([(0,1),(1,2),(2,0)]):
        v[pairs.index(tuple(sorted((i,j)))),0,0,0,col,col] = 1 if i<j else -1
    v -= v.mean(axis=(1,2,3,4),keepdims=True)
    q = delta(green(v))
    assert abs(q[3]).max()==0
    assert abs(dot(v-d(q),quadratic(q)))>1e-7
    print("separated finite test", dot(v-d(q),quadratic(q)))


if __name__ == "__main__":
    run()
