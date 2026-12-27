"""Stress checks for the partial CM chart note. No data for analytic ranks."""
import numpy as np
rng=np.random.default_rng(802715)
def near(a,b):
    np.testing.assert_allclose(a,b,atol=1e-9,rtol=5e-10)
def z(size):return rng.normal(size=size)+1j*rng.normal(size=size)
def gram(x):return np.outer(x,x.conj())
for i in range(900):
    d,k=map(int,(rng.integers(2,8),rng.integers(1,9)))
    h=int(rng.integers(3,64))
    chi=np.exp(2j*np.pi*int(rng.integers(1,(h+1)//2))*np.arange(h)/h)
    a=rng.integers(h,size=d)
    x=z(d)
    e=chi[a]
    rhs=gram(e.real*x)+gram(e.imag*x)
    near((gram(e*x)+gram(e.conj()*x))/2,rhs)
    b1=int(rng.integers(0,k+1))
    b2=k-b1
    # Unequal factors, including either boundary
    p=z((d,d)); q=z((d,d))
    p=p@p.conj().T+np.eye(d)
    q=q@q.conj().T+np.eye(d)
    C=np.linalg.det(p)**b1*np.linalg.det(q)**b2
    u,v=x*e,x*e.conj()
    y=np.vdot(u,np.linalg.solve(p,u))
    w=np.vdot(v,np.linalg.solve(q,v))
    t=.04
    near(np.linalg.det(p+t*gram(u))**b1*np.linalg.det(q+t*gram(v))**b2/C,(1+t*y)**b1*(1+t*w)**b2)
    # Take a real subspace of complex rotations with no invariance requirement
    n=4*k; m=n+4
    b=np.linalg.qr(rng.normal(size=(m,n)))[0]
    g=int(rng.integers(1,h))
    coeff=np.where(rng.integers(0,2,m//2),chi[g],chi[g].conjugate())
    def R(c):
        f,s=np.diag(c.real),np.diag(c.imag)
        return np.block([[f,-s],[s,f]])
    for j in [False,True]:
        c=coeff.copy()
        if j:c[:1]=1
        T=R(c)
        W=b.T@T@b
        r=chi[g].real
        l=np.linalg.norm((T+T.T-2*r*np.eye(m))@b)**2
        cost=(2+4*r*r)*n+2*np.trace(b.T@T@T@b)-8*r*np.trace(W)
        near(l,cost)
        if not j:near(l,0)
        elif abs(1-r)>1e-2:assert l>1e-8
    # Cosine alone at a generator can fake a pure pair (C4, trivial + sign).
    assert np.trace(np.diag([1,-1]))==0 and np.trace(np.diag([1,-1])**2)==2
print("900 mixed-weight and compressed rotation trials passed")
