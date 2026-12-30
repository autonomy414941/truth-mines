"""Schatten skew perturbations, periodic normalization and reversible chains."""
from math import pi,exp,log
import numpy as np
from line_lab import su,star

rng=np.random.default_rng(742673)


def ck(ok,*data):
    if not ok:
        raise ArithmeticError(data)


def schatten(A,p):
    s=np.linalg.svd(A,compute_uv=False)
    return max(s)*(sum((s/max(s))**p))**(1/p)


def skew():
    count=0
    for d in (2,4,15,32):
        for j in range(32):
            X=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
            H=X@star(X)/d
            Y=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
            A=(Y-star(Y))*10**rng.uniform(-5,0)
            for p in (2.,2.1,3.,4.,6.,11.,24.,128.):
                v=schatten(H+A,p)**2
                cost=schatten(H,p)**2+4*schatten(A,p)**2
                ck(v<=cost*(1+1.e-13),p,v,cost)
                count+=1
    # If H has both signs, a degenerate singular value can split linearly.
    H=np.diag([1.,-1.])
    A=np.array([[0.,.001],[-.001,0.]])
    p=2048
    ck(schatten(H+A,p)**2>schatten(H,p)**2+4*schatten(A,p)**2+.001)
    # Removing skew symmetry fails even at p=2.
    ck(1.01**2>1+4*.01**2)
    print(count,"Schatten perturbations and two failed alternatives passed")


def chain():
    # A finite state reversible chain with quaternion increments.
    # The exact periodic moment is a trace of auxiliary tensor powers.
    count=0
    for d in (2,5,9):
        A=rng.exponential(size=(d,d))
        A=A@A.T
        A/=np.linalg.eigvalsh(A)[-1]
        X=rng.normal(size=(d,d,3))*.023
        X=X-X.swapaxes(0,1)
        Y=su(np.concatenate([np.ones((d,d,1)),X],axis=2))
        a=max(np.sqrt(2-2*Y[i,j,0,0].real) for i in range(d) for j in range(d))
        T=np.einsum('ij,ijab->iajb',A,Y).reshape(2*d,2*d)
        W=np.asarray([[A[i,j]*np.kron(Y[i,j],Y[i,j]) for j in range(d)] for i in range(d)])
        W=W.transpose(0,2,1,3).reshape(4*d,4*d)
        for L in (8,16,28,36):
            Z=np.trace(np.linalg.matrix_power(A,L))
            for m in (1,2,L//4,L//2):
                S=np.linalg.matrix_power(A,L-m)
                t=np.trace(np.kron(S,np.eye(2))@np.linalg.matrix_power(T,m)).real/Z
                w=np.trace(np.kron(S,np.eye(4))@np.linalg.matrix_power(W,m)).real/Z
                m2=2-t
                m4=4-4*t+w
                ck(m2>=-1.e-10 and m2<=m*a*a+1.e-10)
                ck(m4>=m2**2-1.e-10 and m4<=10*(m*a*a)**2+1.e-10)
                count+=1
        # Componentwise complex skew interpolation on polynomial
        # increments; even powers are needed for absolute kernel comparison.
        rho=4.5
        J=Y.copy()
        J[:,:,0,0]=1j*J[:,:,0,0].imag
        J[:,:,1,1]=1j*J[:,:,1,1].imag
        for z in (rho,-rho,rho*1j,rho*np.exp(.61j)):
            D=np.eye(2)+z*J+z*z*(Y-J-np.eye(2))
            B=np.einsum('ij,ijab->iajb',A,D).reshape(2*d,2*d)
            for p in (4,8,16):
                ck(schatten(B,p)<2**(1/p)*schatten(A,p)*exp(25*rho**2*a*a))
    print(count,"thermal quaternion chain and complex probe tests passed")


def foils():
    # A non-reversing deterministic rotation drifts ballistically.
    u=.001
    m=200
    ck(abs(np.exp(1j*u*m)-1)**2>150*m*abs(np.exp(1j*u)-1)**2)
    # Interpolating neighboring integer periods incurs the convexity
    # gap of log Z. Unrelated tensor factors can make that gap extensive.
    d=.93
    a=8
    loss=.5*(log(1+d**(a-2))+log(1+d**(a+2)))-log(1+d**a)
    ck(10**6*loss>1000)
    # A scalar Hardy--Littlewood majorant foil at a non-even power.
    # Circulant singular values are moduli of the discrete Fourier transform.
    x=np.arange(10000)*2*pi/10000
    A=np.mean(abs(1+np.exp(1j*x)+np.exp(3j*x))**3)
    B=np.mean(abs(1+np.exp(1j*x)-np.exp(3j*x))**3)
    ck(B>A)
    print("direction, rounded-period and non-even majorant foils passed")


if __name__=="__main__":
    skew()
    chain()
    foils()
