"""Cubic response through two genuine centered blocking steps, including noise."""
import numpy as np

from stencil import D, E, OFFSETS, expq, qmul, unit, average, move
from odd_checks import d, delta, green, dot, faces, quadratic, bracket, pairs, sh
from runs_checks import linear, grad


def face_map(f,adjoint=False):
    n = f.shape[1]*2 if adjoint else f.shape[1]//2
    y = np.zeros((6,)+(n,)*4+(3,))
    for i,(a,b) in enumerate(pairs):
        if adjoint:
            t = np.zeros_like(y[i])
            t[::2,::2,::2,::2] = f[i]
            for j in (a,b):
                t = t+sh(t,j,-1)
        else:
            t = f[i]
            for j in (a,b):
                t = t+sh(t,j)
        for j in D:
            t = (sh(t,j)+2*t+sh(t,j,-1))/4
        y[i] = t if adjoint else t[::2,::2,::2,::2]
    return y


def mat(f,n):
    for _ in range(n):
        f = face_map(f)
    return f


def mult(x,y):
    return x[0]+y[0], x[1]+y[1]+np.cross(x[0],y[0])


def inv(x):
    return -x[0],-x[1]


def shifted(x,i):
    return sh(x[0],i),sh(x[1],i)


def sample(field,z,i):
    return tuple(np.roll(x[i],-np.asarray(z),axis=tuple(D))[::2,::2,::2,::2]
                 for x in field)


def block(field,noise):
    # Imaginary Taylor coefficients of the two independent mean connectors.
    n = noise.shape[1]
    heads = {}
    result = np.zeros((2,)+noise.shape)
    for z in OFFSETS:
        size = sum(map(abs,z))
        a = np.zeros((2,)+(n,)*4+(3,))
        for i in D:
            if z[i]:
                before = tuple(z-z[i]*E[i])
                edge = sample(field,before if z[i]>0 else z,i)
                a += np.stack(mult(heads[before],edge if z[i]>0 else inv(edge)))/size
        heads[z] = a
        for i in D:
            x = mult(a,sample(field,z,i))
            x = mult(x,sample(field,z+E[i],i))
            x = mult(x,inv(shifted(a,i)))
            result[:,i] += 2.**(-4-size)*np.stack(x)
    return mult((noise,0*noise),result)


def path(v):
    w = np.zeros_like(v[0])
    for z in np.ndindex(w.shape[:-1]):
        y = [0]*4
        for i in D:
            for _ in range(z[i]):
                w[z] += v[(i,)+tuple(y)]
                y[i] += 1
    return w


def response(u,etas,connect=True):
    x = u,np.zeros_like(u)
    for eta in etas:
        x = block(x,eta)
    v,q = x
    L = d(v)
    R = d(q)+quadratic(v)
    if connect:
        R += bracket(path(v),L)
    return L,R


def actual(t,u,etas):
    x = expq(np.moveaxis(u,0,-2)*t)
    for eta in etas:
        x = qmul(expq(np.moveaxis(eta,0,-2)*t),unit(average(x)))
    return faces(np.moveaxis(x,-2,0))/t


def step():
    rng = np.random.default_rng(38447)
    theta = rng.normal(size=(6,)+(2,)*4+(3,))
    a = face_map(theta,True)
    phi = face_map(a,True)
    phi -= phi.mean(axis=(1,2,3,4),keepdims=True)
    u = delta(green(phi))
    r = d(u)
    psi = phi-r
    # Use mean-zero sources for periodic Hodge splitting.
    theta -= theta.mean(axis=(1,2,3,4),keepdims=True)
    assert np.max(abs(face_map(face_map(theta,True),True)-phi))<1.e-14
    etas = [.73*delta(a),1.37*delta(theta)]
    L,R = response(u,etas)
    N = face_map(d(etas[0]))+d(etas[1])
    assert np.max(abs(L-mat(r,2)-N))<1.e-13
    D0 = R-mat(quadratic(u),2)
    contact = dot(psi,quadratic(u))
    full = contact+dot(theta,D0)
    assert abs(full-(dot(theta,R)-dot(r,quadratic(u))))<1.e-11
    assert abs(full-contact)>1.e-3

    lam = rng.normal(size=u.shape[1:])
    shifted_u = u-np.moveaxis(grad(lam),-2,0)
    noise_turn = []
    site = lam
    for eta in etas:
        site = site[::2,::2,::2,::2]
        noise_turn.append(bracket(site,eta))
    extra = face_map(d(noise_turn[0]))+d(noise_turn[1])
    assert np.linalg.norm(extra)>1
    assert abs(dot(theta,extra))<1.e-11
    L1,R1 = response(shifted_u,etas)
    D1 = R1-mat(quadratic(shifted_u),2)
    root = lam[(0,)*4]
    change = bracket(root,L)-mat(bracket(lam,r),2)-extra
    assert np.max(abs(L-L1))<1.e-13
    assert np.max(abs(D1-D0-change))<1.e-12
    nuisance = dot(phi,bracket(lam,r))
    assert abs(nuisance)>1.e-5
    assert abs(nuisance+dot(theta,D1-D0))<1.e-10

    # Compare the Taylor engine to independent finite-amplitude quaternions.
    a0 = u+rng.normal(size=u.shape)
    a1,h = linear(np.moveaxis(a0,0,-2))
    v,q = block((a0,0*a0),etas[0])
    assert np.max(abs(np.moveaxis(v-etas[0],0,-2)-a1-grad(h)))<1.e-13
    Lp,Rp = response(a0,etas,False)
    errs = []
    for t in [.005,.0025,.00125]:
        errs.append(float(np.max(abs(actual(t,a0,etas)-Lp-t*Rp))))
    assert 3.85 < errs[-2]/errs[-1] < 4.15
    print("quadratic errors",errs)
    print("bare projected contribution, full sum, frame, extra norm",
          contact,full,nuisance,np.linalg.norm(extra))

    # Away from the response vector there is no automatic noise cancellation.
    theta2 = rng.normal(size=theta.shape)
    assert abs(dot(theta2,extra))>1
    # Magnetic response can acquire a time component from endpoint gradients.
    h = rng.normal(size=(6,)+(8,)*4+(3,))
    h[[2,4,5]]=0
    s = delta(green(h))
    assert np.max(abs(s[3]))==0
    f,z = linear(np.moveaxis(s,0,-2))
    assert np.max(abs(f[...,3,:]))==0
    assert np.max(abs(grad(z)[...,3,:]))>1.e-4


if __name__=="__main__":
    step()
