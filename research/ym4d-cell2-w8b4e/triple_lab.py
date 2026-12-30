"""Synthetic common-site broad windings and gauge covariance.
Test arrays only. See check_triple.py for the graph tests.
"""
from itertools import product, combinations
from math import sin,cos
import numpy as np
from line_lab import step,check,gauge,su,chain
from check_triple import obs

def positions(m,axis=None,x=None):
    if axis is None:
        return [(a,b,(-a-b)%m) for a,b in product(range(m),repeat=2)]
    out=[]
    for a,b in product(range(m),repeat=2):
        r=[0,0,0]
        r[axis]=x
        r[(axis+1)%3]=a
        r[(axis+2)%3]=b
        out.append(tuple(r))
    return out

def slab(U,m,i,x,y):
    j,k=(i+1)%3,(i+2)%3
    L=U.shape[1]
    turns=range(m if x is None else x+1,L if y is None else y)
    left=positions(m) if x is None else positions(m,i,x)
    right=positions(m) if y is None else positions(m,i,y)
    d=m*m
    A=np.zeros((d,2,d,2),complex)
    for a,b in product(range(d),repeat=2):
        start=left[a]
        end=right[b]
        last=end[i]+(L if y is None else 0)
        for h in turns:
            p=start
            W=np.eye(2)
            for ax,inc in [(i,h-start[i]),(j,end[j]-start[j]),(k,end[k]-start[k]),(i,last-h)]:
                v,p=step(U,p,ax,inc)
                W=W@v
            check(p==end)
            A[a,:,b,:]+=W/(d*len(turns))
    return A.reshape(2*d,2*d)

def traces(U,m,p):
    L=U.shape[1]
    check(L%m==0 and L>=4*m)
    # In this diagnostic each central slab has length m.
    faces=[None]+list(range(2*m,L,m))+[None]
    Y=[chain([slab(U,m,i,x,y) for x,y in zip(faces[:-1],faces[1:],strict=True)],p)
       for i in range(3)]
    out=[]
    for d in (1,2,3):
        for ind in combinations(range(3),d):
            W=np.eye(2*m*m)
            for j in ind:
                W=W@Y[j]
            out.append(np.trace(W).real/2)
    return np.array(out)

def run():
    rng=np.random.default_rng(2971)
    L,m=12,3
    angles=[.673,.35,1.09]
    U=np.zeros((3,L,L,L,2,2),complex)
    for i,theta in enumerate(angles):
        U[i]=su(np.array([cos(theta/L),sin(theta/L),0,0]))
    V=su(rng.normal(size=(L,L,L,4)))
    expected=np.array([cos(sum(angles[j] for j in ind)) for d in (1,2,3)
                       for ind in combinations(range(3),d)])
    flat=traces(gauge(U,V),m,None)
    check(np.max(abs(flat-expected))<1e-12)
    delta=rng.normal(size=(3,L,L,L,4))*.014
    delta[...,0]=1.
    U=su(delta)@U
    base=traces(U,m,None)
    def signs(cut):
        return np.array([(-1)**int(cut in ind) for d in (1,2,3)
                         for ind in combinations(range(3),d)])
    for p in (None,5,10):
        value=traces(U,m,p)
        for i in [-1,0,1,2]:
            G=gauge(U,V)
            if i!=-1:
                G[i][tuple(2*m if j==i else slice(None) for j in range(3))]*=-1
            check(np.max(np.abs(traces(G,m,p)-signs(i)*value))<1e-11)
        print("common set, seven joint traces, order",p,"error",np.max(abs(base-value)))
    # Sign convention for three mutually orthogonal imaginary quaternions.
    tri=np.eye(4)[1:]
    mats=su(tri)
    check(abs((mats[0]@mats[1]@mats[2]).trace()/2+obs(tri)[-1])<1e-12)
    print("JOINT_LINE_CHECKS_OK")

if __name__=='__main__':
    run()
