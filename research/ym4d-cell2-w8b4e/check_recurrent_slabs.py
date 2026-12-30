"""Even arcs, signed spectra, and recurrent reversible marks.

Run from this directory. The cyclic enumeration uses a positive
non-diagonal scalar transfer and fully signed matrix markings.
"""
from fractions import Fraction
from itertools import product
from math import pi
import numpy as np
from check_slab_moments import model, power, exact
from check_curvature_metric import need, near, rot, conj, unit, im, mul

rng=np.random.default_rng(44583)


def polynomial():
    checked=0
    for h in range(2,65,2):
        for a,b in product(range(-37,38),[1,2,3,7,9]):
            x=Fraction(a,b)
            v=sum((h-i)*x**(i-1) for i in range(1,h))
            need((x-1)**2*v==x**h-h*x+h-1 and v>0)
            if x==1:
                need(v==h*(h-1)//2)
            checked+=1
    # A signed rotation transfer can have spectrum below -2 in
    # units of a small scalar eigenvalue. Evenness cannot be dropped
    # from this polynomial proof.
    need(sum((3-i)*(-3)**(i-1) for i in range(1,3))==-1)
    print(checked,"rational convexity tests and an odd-length sign failure")


def variance():
    count=0
    worst=0.
    alternating=0
    for n,d,h in product([2,3],[1,2,4],[2,4,6]):
        for _ in range(3):
            t,a,r,e=model(d,n)
            A=(a[:,:,None,None]*r).transpose(0,2,1,3).reshape(2*n,2*n)
            B=(e*a[:,:,None]).transpose(0,2,1).reshape(2*n,n)
            row=np.einsum('ij,ija,ijab->ijb',a,e,r).reshape(n,2*n)
            near(row,-B.T)
            near(A,A.T)
            alpha,Q=np.linalg.eigh(A)
            lam,U=np.linalg.eigh(t)
            need(alpha[0]<0 and min(lam)>0)
            alternating+=int(alpha[0]<-2*min(lam)**d)
            for L in [h*d+1,(h+3)*d+2]:
                full=exact(t,a,r,e,L,d,h,1)[1]
                z=np.trace(power(t,L))
                diag=h*np.trace(power(t,L-d)@(a*(e*e).sum(axis=2)))/z
                off=sum((h-i)*np.trace(power(t,L-(i+1)*d)@B.T@power(A,i-1)@B)
                        for i in range(1,h))
                Y=Q.T@B@U
                # Evaluation without division by very small eigenvalues.
                q=sum((h-i)*lam[None,:]**(L-(i+1)*d)*alpha[:,None]**(i-1)
                      for i in range(1,h))
                near((q*Y**2).sum(),off)
                need(np.min(q)>-1.e-12 and off>=-1.e-12)
                near(diag-2*off/z,full)
                need(0<=full<=diag+2.e-12 and diag<=h+1.e-12)
                count+=1
                worst=max(worst,full/diag)
    need(alternating>0)
    # Drift if reversal is omitted. For h>1 the same e on every
    # step and R=I gives h^2 > h on a one-state chain.
    need(sum([1]*12)**2==144>12)
    print(count,"cyclic direct sums,",alternating,"models below -2, max ratio",worst)


def marks():
    num=1000
    def samples():
        return unit(rng.normal(size=(num,4)))
    A,D,E,F,B,C=[samples() for _ in range(6)]
    # Indicated boundary word goes right, up, left, down.
    Q=mul(mul(A,D),mul(E,F))
    Qr=mul(mul(conj(A),conj(F)),mul(conj(E),conj(D)))
    near(Qr,mul(mul(conj(A),conj(Q)),A))
    def mark(B,A,C,Q):
        V=mul(mul(B,A),C)
        e=rot(B,im(Q)/np.maximum(.45,np.linalg.norm(im(Q),axis=1)[:,None]))
        return V,e
    V,e=mark(B,A,C,Q)
    W,f=mark(conj(C),conj(A),conj(B),Qr)
    near(W,conj(V))
    near(f,-rot(conj(V),e))
    # Dropping the rotation of the vector from the marked step
    # origin to the actual boundary spoils the sign.
    need(np.linalg.norm(im(Qr)+rot(conj(V),im(Q)))>20)
    for h in [2,6,12,48]:
        name=samples()[0]
        total=np.zeros(3)
        H=B[0]
        for i in range(h):
            total+=rot(H,rot(conj(B[i]),e[i]))
            H=mul(H,A[i])
            H=mul(mul(H,C[i]),B[i+1])
        direct=np.zeros(3)
        R=np.array([1.,0,0,0])
        for i in range(h):
            direct+=rot(R,e[i])
            R=mul(R,V[i])
        near(total,direct)
        # Replacing each joined seam by a nearby unit product.
        approx=np.zeros(3)
        H=B[0]
        bound=0.
        for i in range(h):
            approx+=rot(H,rot(conj(B[i]),e[i]))
            S=mul(C[i],B[i+1])
            T=unit(S+1.e-4*name)
            H=mul(mul(H,A[i]),T)
            bound+=2*(h-1-i)*np.linalg.norm(T-S)
        need(np.linalg.norm(approx-direct)<=bound+1.e-12)
    print(num,"quaternion reversals, 4 joined arcs and a missing-transport foil")


def alignment():
    for h in [2,6,40,1000]:
        bins=(160*h)**3
        need(4*np.sqrt(3)/(160*h)<1/(20*h))
        for k in range(1,200):
            # Even stride r>=20. Substitution uses 13 steps
            # straddling 1/2 + r/2, leaving two equal stubs.
            r=20*k
            start,end=r//2-6,r//2+7
            need(start-1==r-end>=3)
            need(end-start==13 and start+end==r+1)
            for d in [2,4,2**16]:
                need((r*d+d)%2==0)
                need((end+2)*d<(r+1)*d)
        need(.75**2*h*h>h if h>2 else True)
        # Test the coherence property on translated Gram data from
        # a genuinely rotating, nonconstant three-vector sequence.
        for _ in range(8):
            axis=unit(rng.normal(size=3))
            v=unit(rng.normal(size=3))
            theta=rng.uniform(0,pi)
            m=1
            while m<=bins and abs(np.sin(20*m*theta))>1/(40*h):
                m+=1
            need(m<=bins)
            angle=np.arange(h)*(20*m*theta)
            R=np.column_stack([np.cos(angle),np.sin(angle)[:,None]*axis])
            track=rot(R,v)
            need(np.max(np.linalg.norm(np.diff(track,axis=0),axis=1))<1/(10*h))
            need(np.linalg.norm(track.sum(axis=0))>.9*h)
    print("seam and coherent recurrence geometry through h=1000")


if __name__=="__main__":
    polynomial()
    variance()
    marks()
    alignment()
