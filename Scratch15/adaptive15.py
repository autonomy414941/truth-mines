"""Check the unequal-mesh Schur updates on quaternionic matrices.
This verifies algebraic identities, not existence of a joint volume."""
import numpy as np
from scipy.linalg import block_diag
from numpy.linalg import eigvalsh, norm
rng = np.random.default_rng(610970)
def adj(a): return a.conj().T
def unit(n): return np.eye(n, dtype=complex)
def sc(a): return np.kron(a, unit(2))
def randomq(n,m):
    z,w,u,v=rng.standard_normal((4,n,m))
    return (sc(z)+np.kron(w,np.diag([1j,-1j]))
            +np.kron(u,np.array([[0,1],[-1,0]]))
            +np.kron(v,np.array([[0,1j],[1j,0]])))
def square(a): return a@adj(a)
def det(a): return abs(np.linalg.det(a))**.5
def check(a,b):
    assert norm(a-b) < 3e-8*(1+norm(b)), norm(a-b)
def unpack(data,U,b):
    d,x,k=data
    return np.block([[d,x@adj(U)],[U@adj(x),unit(len(U))/b+U@k@adj(U)]])
def test(n=1000):
    negatives=0
    for _ in range(n):
        k,d,b=rng.integers(1,5,size=3)
        D=square(randomq(d,d))/10-rng.uniform(-2,2)*unit(2*d)
        B=randomq(d,k)
        K=square(randomq(k,k))/20-rng.uniform(.5,.999)*unit(2*k)
        def deformation(z):
            a=unit(2*k)+sc(np.diag(z))@K
            t=np.linalg.solve(a,sc(np.diag(z)))
            return det(a),(D-B@t@adj(B),B-B@t@K,K-K@t@K)
        z=rng.uniform(0,.99,k)
        i=rng.integers(k)
        e=unit(2*k)[:,2*i:2*i+2]
        h=rng.random()*(1-z[i])
        z1=z.copy()
        z1[i]+=h
        g,(D0,B0,K0)=deformation(z)
        g1,data1=deformation(z1)
        U=sc(np.vstack([np.diag(np.sqrt(rng.random(k)/3)) for j in range(3)]))
        A=unpack((D0,B0,K0),U,b)
        if min(eigvalsh(A))<0: negatives+=1
        p=np.vstack([B0@e,U@K0@e])
        kap=(adj(e)@K0@e)[0,0].real
        check(g1,g*(1+kap*h))
        check(unpack(data1,U,b),A-square(p)*h/(1+h*kap))
        check(unpack((D0,B0,K0),np.vstack([U,h**.5*adj(e)]),b),
              np.block([[A,p*h**.5],[adj(p)*h**.5,(1/b+h*kap)*unit(2)]]))
        # Verify the PSD squeeze for a variable tail coupled to the b repetitions.
        W=sc(np.diag(np.sqrt(rng.random(k))))*10**rng.uniform(-6,-1)
        delta=norm(W)
        q=randomq(k,1)
        v=randomq(d,1)
        R=sc(np.ones((b,1)))
        X0=block_diag(A,np.zeros((2*b,2*b)))+square(np.vstack([v,U@q,R]))
        E=block_diag(unit(2*d),U,unit(2*b))
        LT=K0+square(q)
        L=np.vstack([B0+v@adj(q),LT,R@adj(q)])
        X=block_diag(unpack((D0,B0,K0),np.vstack([U,W]),b),np.zeros((2*b,2*b)))
        X+=square(np.vstack([v,U@q,W@q,R]))
        order=np.r_[0:len(A),len(A)+len(W):len(X),len(A):len(A)+len(W)]
        X=X[np.ix_(order,order)]
        check(X,np.block([[X0,E@L@adj(W)],[W@adj(L)@adj(E),unit(len(W))/b+W@LT@adj(W)]]))
        C=norm(L)+delta*norm(LT)
        YZ=block_diag(X0-C*delta*square(E),unit(len(W))/b-C/delta*square(W))
        assert min(eigvalsh(X-YZ))>=-1e-9
    print("Schur steps, repeated pivots, tail order",n,"indefinite or negative",negatives)
    for N in (256,1024,4096,16384,65536):
        worst=0
        for _ in range(40):
            b=rng.integers(1,10)
            r=rng.uniform(.15,3)
            w=rng.exponential(size=N)
            w/=sum(w)
            s=np.cumsum(w)-w
            a=1+s*(r-1)
            rates=1+b*w*(r-1)/a
            assert min(rates)>0
            err=abs(sum(np.log(rates))-b*np.log(r))
            assert err<2*sum((b*w*(r-1)/a)**2)+1e-10
            # After dropping the other indices, the corrected pivot vanishes.
            diff=(r-1)-(r-1)/a-s*(r-1)**2/a
            assert max(abs(diff))<1e-12
            worst=max(worst,err)
        print(N,"worst log product error",worst)
if __name__=="__main__":test()
