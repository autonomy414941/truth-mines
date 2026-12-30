"""Checks for a four-link obstruction to deterministic seam transports."""
from itertools import combinations,product
from math import cos,sin
import numpy as np
from check_transfer import multiply, inv, real

rng = np.random.default_rng(7407)


def need(ok,*data):
    if not ok:
        raise ArithmeticError(data)


def qmul(a,b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],
                 a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]


def vector():
    a = rng.normal(size=4)
    return a/np.linalg.norm(a)


def frame():
    x = vector()
    return np.stack([qmul(qmul(x,q),x*np.array([1,-1,-1,-1]))[1:]
                     for q in np.eye(4)[1:]],axis=1)


def mat(a):
    x,y,z = a[1:]
    return np.array([[0.,-z,y],[z,0.,-x],[-y,x,0.]])-a[0]*np.eye(3)


def jets():
    I = np.eye(3)
    # The tangential pair gives a 3-by-3 matrix with two unit singular values.
    tests = 0
    for a in [vector() for _ in range(50)]+[q for q in np.eye(4)]:
        x,y = rng.normal(size=(2,3))
        expected = qmul(qmul(np.r_[0,x],np.r_[0,y]),a)[0]
        need(abs(x@mat(a)@y-expected)<1.e-12)
        vals=np.linalg.svd(mat(a),compute_uv=False)
        need(np.linalg.norm(vals-[1.,1.,abs(a[0])])<1.e-12)
        for _ in range(30):
            O,P = frame(),frame()
            # Rotations are determined by their action on any two independent
            # rows. The difference has equal nonzero singular values.
            eps = np.linalg.norm(mat(a)@(O-P))
            need(2*eps**2+1.e-12>=np.linalg.norm(O-P)**2)
            tests+=1
    # Determinant minus one is an actual counterexample to using just
    # mixed pairs. Conjugating every link fixes every quadratic jet at one.
    a=np.array([1.,0.,0.,0.])
    need(np.linalg.norm((-I)@mat(a)@(-I)-mat(a))==0)
    i,j,k = np.eye(4)[1:]
    need(qmul(qmul(i,j),k)[0] == -1 and qmul(qmul(-i,-j),-k)[0] == 1)
    # At rank two fixed rows do not pin a reflection in the kernel.
    H=np.diag([-1.,1.,1.])
    need(np.linalg.norm(mat(i)@(H-I))==0)
    need(np.linalg.norm(i[1:]-H@i[1:])>1.)
    print(tests,"pair rigidity checks, rank-two and reversed triple foils passed")


def tangent_averaging():
    # Independent perturbations in tangent spheres at one or two radii.
    # The mixed linear-linear, linear-linear-linear and radial-linear
    # probes kill every sum of single-link terms.
    axes = np.r_[np.eye(3),-np.eye(3)]
    dirs = np.tile(axes,(2,1))
    signs = np.repeat([-1.,1.],6)
    bases = np.arange(12)
    trials = list(product(bases,repeat=4))
    grids = np.array(trials)
    B = np.eye(4)
    T = np.empty((4,)*4)
    for a,b,c,d in product(range(4),repeat=4):
        T[a,b,c,d] = real(multiply(multiply(a,b),multiply(c,d)))
    O = []
    for _ in range(4):
        A = np.column_stack([qmul(q,vector()) for q in B])
        A,_ = np.linalg.qr(A)
        O.append(A)
    # Raw tensor difference, deliberately not invariant.
    T -= np.einsum('abcd,ai,bj,ck,dl->ijkl',T,*O,optimize=True)
    linear = rng.normal(size=(4,4))
    for t in (.23,.1,.03):
        theta=np.repeat([t,2*t],6)
        W = np.c_[np.cos(theta), np.sin(theta)[:,None]*dirs]
        F = np.einsum('abcd,ia,jb,kc,ld->ijkl',T,W,W,W,W,optimize=True).ravel()
        for j in range(4):
            F += W[grids[:,j]]@linear[j]
        S=(sin(t)+sin(2*t))/6
        C=(cos(t)+cos(2*t))/2
        R=(cos(2*t)-cos(t))/2
        ds=[dirs[grids[:,j]] for j in range(4)]
        F2=np.einsum('n,na,nb->ab',F,ds[0],ds[1])/len(F)
        F3=np.einsum('n,na,nb,nc->abc',F,*ds[:3])/len(F)
        F1=np.einsum('n,na,n->a',F,ds[0],signs[grids[:,1]])/len(F)
        need(np.linalg.norm(F2/S**2/C**2-T[1:,1:,0,0])<2.e-8)
        need(np.linalg.norm(F3/S**3/C-T[1:,1:,1:,0])<2.e-8)
        need(np.linalg.norm(F1/S/R/C**2-T[1:,0,0,0])<2.e-8)
    print("two-radius probes over",len(F)*3,"four-link displacements passed")


def incidence():
    # Test the vertex sign lift on actual periodic quaternion frames. Signed
    # corner factorizations carry exactly the parity of an edge coboundary.
    for L in (4,6,12):
        for _ in range(30):
            g = rng.integers(0,8,size=(L,L))
            z = rng.integers(0,2,size=(L,L,2))
            def path(x,i):
                y = list(x)
                y[i] = (y[i]+1)%L
                return tuple(y)
            R = {}
            for x in product(range(L),repeat=2):
                for i in range(2):
                    a,b = int(g[x]),int(g[path(x,i)])
                    R[x,i]=[multiply(multiply(a,v),inv(b))^int(4*z[x][i])
                            for v in range(8)]
            signs=[]
            for x in product(range(L),repeat=2):
                edges=[(x,0),(path(x,0),1),(path(x,1),0),(x,1)]
                P=[R[e] for e in edges]
                sign=int(z[x][0]^z[path(x,0)][1]^z[path(x,1)][0]^z[x][1])
                signs.append(sign)
                for _ in range(10):
                    u=[int(t) for t in rng.integers(0,8,size=4)]
                    v=[P[j][u[j]] for j in range(4)]
                    w=lambda a: real(multiply(multiply(a[0],a[1]),inv(multiply(a[3],a[2]))))
                    need(w(v)==(-1)**sign*w(u))
            need(sum(signs)%2==0 and (sum(signs)+1)%2==1)
    print("90 periodic Q8 assignments, odd two-cycle obstruction passed")


if __name__=="__main__":
    jets()
    tangent_averaging()
    incidence()
