"""Deterministic quadrature of the complete bridge identity in scalar transfer tests.
The input points carry counting measure. The quadrature is diagnostic only.
"""
import numpy as np
from scipy.special import roots_legendre,roots_hermitenorm,softmax
from math import sqrt,pi

def run(b,V,x,order):
    V=np.array(V); x=np.array(x)
    c=sqrt(b)*x
    slope=((V[:,None]+V[None,:])-(x[:,None]-x[None,:])**2)/2
    W=np.exp(b*slope)
    l,U=np.linalg.eigh(W)
    psi=abs(U[:,-1]); f=U[:,-2]/psi
    q=l[-2]/l[-1]
    mu=psi[:,None]*W*psi[None,:]/l[-1]
    a=np.log(psi)+b/2*V
    pair=f[:,None]*f[None,:]
    exact=2*b*np.sum(mu*(pair-q)*slope)
    boundary=2*b*q*((f*f-1)*V@psi**2)
    N,H=roots_hermitenorm(order)
    H=H/sqrt(2*pi)
    t,A=roots_legendre(order)
    def score(z,s):
        e=(c-z[...,None])/s
        w=softmax(a-s*e**2/2,axis=-1)
        u=(w*e).sum(axis=-1)
        y=(w*(e-u[...,None])**2).sum(axis=-1)
        B=(w*f*(e-u[...,None])).sum(axis=-1)
        return u,y-1/s,B
    total=np.zeros(3)
    for t_,w_ in zip(t,A):
        s=(1+t_)/2; r=1-s; k=s*r
        z=(c[:,None]*r+c[None,:]*s)[...,None]+sqrt(k)*N
        u,v,du=score(z,s)
        U,Vv,dv=score(z,r)
        # Subtract a common zero-contribution singular term conditional on the endpoints.
        pot=-v-Vv-(u+U)**2/2-(1-N*N/2)/k
        total+=w_/2*np.array([np.sum(mu*((du*dv)@H)),
                              np.sum(mu*(pair-q)*(pot@H)),
                              np.sum(mu*((du*du)@H))])
    cross,neutral,cost=total
    err=abs(exact-cross-neutral)
    return (q,exact,cross,neutral,boundary,err,abs(cost-(1-q*q)))
if __name__=="__main__":
    tests=[(.3,[.2,-.9],[-1,1]),(1,[0.,0.],[-1,1]),(1,[.3,-.8],[-1,1]),
           (.8,[.2,-.1,1.2],[-1,0,1]),(1.2,[.1,-.5,.6],[-1,0,1]),
           (2,[0,0],[-1,1])]
    for b,V,x in tests:
        res=run(b,V,x,512)
        assert max(res[-2:])<2e-8
        print(' '.join('% .11g'%v for v in res),flush=True)
