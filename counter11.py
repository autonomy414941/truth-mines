"""Adversarial checks of the ordered Euler obstruction. Exact until the optional diagnostics."""
from itertools import product
from math import prod
from pathlib import Path
import numpy as np
import sympy as sp


def all_ternary(d):
    return np.array(list(product((-1, 0, 1), repeat=d*d)), dtype=np.int64).reshape(-1,d,d)


def tr(a):
    return np.trace(a, axis1=-1,axis2=-2)


def det(a):
    if a.shape[-1]==2:
        return a[...,0,0]*a[...,1,1]-a[...,0,1]*a[...,1,0]
    o=np.zeros(a.shape[:-2],dtype=np.int64)
    for i in range(3):
        for t in (-1,1):
            o+=t*a[...,0,i]*a[...,1,(i+t)%3]*a[...,2,(i+2*t)%3]
    return o


def irreducible(a,b):
    # Burnside test via exact Z-linear span over Q
    mats=[sp.eye(len(a))]
    rows=sp.Matrix([list(mats[0])])
    for m in mats:
        for x in (a,b):
            p=m*sp.Matrix(x)
            n=rows.col_join(sp.Matrix([list(p)]))
            if n.rank()>len(mats):
                rows=n
                mats.append(p)
    return len(mats)==len(a)**2


def check_all(d):
    ab=all_ternary(d)
    # det(I+tA)=1+t.  In d<=3 this is equivalent to the three tests.
    ab=ab[(tr(ab)==1)&(tr(ab@ab)==1)&(det(ab)==0)]
    matches=noncommuting=0
    for a in ab:
        b=ab[tr(a@ab)==1]
        if d==3:
            b=b[(det(a+b)==0)&(det(a-b)==0)]
        # Polarization at 1,-1 forces the two mixed terms of the cubic to vanish.
        assert (tr(a@a@b)==1).all() and (tr(a@b@b)==1).all()
        matches+=len(b)
        noncommuting+=np.any(a@b!=b@a,axis=(-2,-1)).sum()
        for r in (0,1,2,3,4,7,11,28):
            h=(2*r-1)*a-a@a+2*b
            assert (tr(h)==2*r).all()
            assert (tr(h@h)==4*r*r).all()
    print(f"{d}x{d}: {len(ab)} choices per matrix, {matches} pencils, {noncommuting} noncommuting.")


def example():
    a=np.array([[1,0,0],[0,0,1],[0,0,0]],dtype=np.int64)
    b=a+np.array([[0,1,-1],[0,1,-1],[1,0,-1]],dtype=np.int64)
    assert irreducible(a,b)
    x,y,r,l=sp.symbols("x y r l")
    A,B=sp.Matrix(a),sp.Matrix(b)
    assert (sp.eye(3)-x*A+y*B).det().expand()==1-x+y
    H=(r-sp.Rational(1,2))*A-A**2/2+B
    assert ((l*sp.eye(3)-H).det()-l**3+r*l**2+sp.Rational(1,2)).expand()==0
    print("Full algebra, exact characteristic polynomial z^3-r*z^2-1/2.")
    # Changing the local reciprocal coefficient to allow a^2 changes the theorem.
    # This is the second order Taylor expansion of F_p=(1-x+y)^(-1/r) I_r.
    for k in range(2,9):
        Z=sp.eye(k)
        C=Z/k
        Q=((k+1)*Z)/(2*k*k)
        D=-C
        G=-(k-sp.Rational(1,2))*C+(Q-C**2/2)+D
        assert G==-Z
    print("Fractional scalar factors pass the high-rank splitting test, as they must.")
    return a,b


def diagnostics(file):
    a,b=example()
    n=np.loadtxt(file,dtype=np.int64,skiprows=5)
    ps=n[:,0]
    assert len(ps)==78498
    for i,(N,r) in enumerate([(32,0),(800,1),(18496,2),(389,2),(5077,3)]):
        p=ps[N%ps!=0];u=np.log(p)
        ap=n[N%ps!=0,i+1]
        assert np.max(ap*ap-4*p)<=0
        s=ap/p
        rho=np.cumsum(s+(r-0.5)/p)
        eta=np.cumsum(s*s-1/p)
        # Discrete gauge check at a finite end. Any centering works for telescoping.
        t=0.025
        w=np.exp(-t*u)
        x=s*w;y=w*w/p
        D=np.eye(3)-x[:,None,None]*a+y[:,None,None]*b
        assert np.max(abs(np.linalg.det(D)-(1-x+y)))<1e-12
        P=np.linalg.inv(D)
        R=-(rho-rho[-1])*w
        U=np.broadcast_to(np.eye(3),P.shape).copy()
        U[:,0,0]=np.exp(R);U[:,1,2]=R
        V=np.linalg.inv(U)
        G=U@P@np.roll(V,1,axis=0)
        # Last gauge is identity. Compare products using two different groupings.
        seq=np.eye(3)
        for pp in P:seq=pp@seq
        while len(G)>1:
            sub=G[1::2]@G[:len(G)//2*2:2]
            G=np.concatenate((sub,G[-1:])) if len(G)%2 else sub
        err=np.linalg.norm(G[0]-seq)/np.linalg.norm(seq)
        print(f"N={N} r={r}: gauge relative error {err:.2g}, centered prime drifts {rho[-1]:.4g} {eta[-1]:.4g}")
        assert err<2e-9


if __name__=="__main__":
    import sys
    for d in (2,3): check_all(d)
    if len(sys.argv)>1:diagnostics(sys.argv[1])
    else:example()

