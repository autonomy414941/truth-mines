"""Offset boxes for joint marked increments of a Gaussian times a PSD kernel.
All random models here have fixed seeds, finite alphabets and exact sums over
pairs (up to floating point roundoff). No Wilson statistics are inferred.
"""
from collections import defaultdict
from itertools import product
from math import factorial, prod, sqrt
import numpy as np
from numpy.polynomial import Polynomial

rng = np.random.default_rng(283711)


def need(x,*args):
    if not x:
        raise ArithmeticError(args)


def one_probe(x,p,b,h):
    """One-sided coherent derivative at x with a bare second side."""
    delta=p(x[None,:])-p(x[:,None])
    H=np.zeros((h*p.degree()+1,len(x),len(x)))
    for j,t in enumerate(x):
        q=(p-p(t))**h
        for k in range(len(H)):
            H[k,j]=q.deriv(k)(x)/sqrt(factorial(k)*b**k)
    need(np.max(abs(H[0]-delta**h))<2.e-10)
    gram=np.einsum('kij,kji->ij',H,H)
    sigma=max(np.sqrt(sum(factorial(i)*(h/b)**i*v*v for i,v in
                 enumerate(p(Polynomial([t,1])).coef) if i)) for t in x)
    bins=np.floor(p(x)/sigma).astype(int)
    mask=bins[:,None]==bins[None,:]
    need(np.max(abs(gram[mask]))<=(2*sigma)**(2*h)*(1+1.e-9))
    return gram,delta**h,sigma,bins


def boxes():
    total,nb,off=0,0,0
    for d in (1,2,3,4):
        for j in range(12):
            n=22
            X=rng.uniform(-1,1,(d,n))
            F=rng.normal(size=(n,6))
            # The pointwise square of a PSD matrix is PSD and nonnegative.
            K=(F@F.T)**2+.02
            # Include correlated coordinates and highly nonuniform priors.
            X[-1]=.3*X[-1]+.7*X[0]
            v=rng.normal(size=n)
            K*=np.exp(v[:,None]+v[None,:])
            b=rng.uniform(4,50)
            K*=np.exp(-.5*b*np.sum((X[:,:,None]-X[:,None,:])**2,axis=0))
            K/=K.sum()
            G=K.copy()
            D=K.copy()
            labels=[]
            factors=[]
            for t in range(d):
                p=Polynomial(rng.uniform(-.6,.6,4))
                h=int(rng.choice([2,3,4]))
                A,B,s,q=one_probe(X[t],p,b,h)
                labels.append(q)
                weight=(2*s)**h
                G*=A/weight**2
                D*=B/weight
                factors.append(h)
            # Compare marked-marked, marked-bare and bare-bare features.
            J=np.block([[G,D],[D.T,K]])
            need(np.min(np.linalg.eigvalsh(J))>-1.e-9,np.min(np.linalg.eigvalsh(J)))
            groups=defaultdict(list)
            for i,key in enumerate(zip(*labels)):
                groups[key].append(i)
            masses=defaultdict(float)
            for (a,A),(c,C) in product(groups.items(),repeat=2):
                I=np.ix_(A,A)
                R=np.ix_(A,C)
                U=np.ix_(C,C)
                lhs=abs(D[R].sum())
                need(lhs**2<=G[I].sum()*K[U].sum()+1.e-12)
                need(G[I].sum()<=K[I].sum()+1.e-12)
                r=tuple(abs(i-j) for i,j in zip(a,c))
                if min(r)>=2:
                    want=K[R].sum()*prod(((u-1)/2)**h for u,h in zip(r,factors))
                    need(want<=lhs+1.e-11)
                    masses[tuple(j-i for i,j in zip(a,c))]+=lhs
                    off+=1
                nb+=1
            need(max(masses.values(),default=0)<=1+1.e-10)
            total+=1
    need(off>0)
    print(total,"joint Gram tests,",nb,"box pairs,",off,"separated pairs")


def foils():
    # A positive entrywise pair law without the PSD complement can place
    # all its mass on a large increment at any Gaussian precision.
    K=np.array([[0.,1.],[1.,0.]])
    b=50.
    X=np.array([-1.,1.])
    A=K*np.exp(-b*(X[:,None]-X[None,:])**2/2)
    A/=A.sum()
    need(np.linalg.eigvalsh(K)[0]<0 and A[0,1]+A[1,0]==1.)
    need(((X[:,None]-X[None,:])**2*A).sum()>100/b)
    # Repeating one coordinate in every probe invalidates disjoint-group
    # convolution. Gaussian even moments illustrate the factorial excess.
    for s in (6,20,60):
        need(prod(range(1,2*s,2))>2**s)
    # Unrestricted same-side differentiated Gram can greatly exceed the
    # bare scale on a distant pair, even for the identity polynomial.
    G,_,u,_=one_probe(X,Polynomial([0,1]),b,4)
    need(abs(G[0,1])>1.e5*u**8)
    # Absolute values cannot replace separated-sign sums with odd h.
    _,D,_,_=one_probe(X,Polynomial([0,1]),b,3)
    need((A*D).sum()==0 and (A*abs(D)).sum()==8)
    print("non-PSD, repeated coordinate, distant pair and sign foils passed")


if __name__=="__main__":
    boxes()
    foils()
