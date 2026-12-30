"""Stress finite heat-weighted state coordinates and shifted band comparisons."""
from math import log,exp
from itertools import product
import numpy as np


def need(x,*args):
    if not x:
        raise ArithmeticError(args)


def near(a,b,atol=1.e-9):
    need(np.allclose(a,b,atol=atol,rtol=1.e-9),np.max(abs(a-b)))


def rare(n,k,c=1.):
    # One main state, k identical rare wells. A visit to a different
    # rare well must go through the main state. Initialize symmetrically.
    eps=1/n**2
    pi=np.r_[1-eps,np.full(k,eps/k)]
    P=np.zeros((k+1,k+1))
    for j in range(1,k+1):
        P[j,0]=c/n
        P[0,j]=c/n*pi[j]/pi[0]
    P+=np.diag(1-P.sum(axis=1))
    T=np.sqrt(pi[:,None]/pi[None,:])*P
    near(T,T.T)
    need(np.linalg.eigvalsh(T)[0]>0)
    return T,pi


def well_foil():
    for k in (2,4,8):
        for m in (31,201,1601,6401):
            L=k*m
            n=L//2
            T,pi=rare(n,k)
            S=np.r_[0,np.roll(np.arange(1,k+1),1)]
            H=np.r_[0,np.roll(np.arange(1,k+1),n%k)]
            near(np.linalg.matrix_power(np.eye(k+1)[S],n),np.eye(k+1)[H])
            j=np.linalg.matrix_power(T,n)
            v=np.diag(j@j)
            w=np.diag(j[:,H])
            need(np.linalg.eigvalsh(T)[-2] <=1-.98/n)
            need(sum(v[1:])/sum(v)>.15)
            need(sum(w[1:])/sum(w)<2/n**2)
            need(pi[1:].sum()<2/n**2)
            need(sum(w[:1])>.95)
            need(np.trace(np.linalg.matrix_power(T,n//2))<k+1)
        print("fixed two-part",k,"thermal rare mass",sum(v[1:])/sum(v),
              "shifted rare mass",sum(w[1:])/sum(w))


def circle(L,a):
    p=np.arange(L)
    decay=4*a*L*np.sin(np.pi*p/L)**2
    def power(t):
        row=np.fft.ifft(np.exp(-t*decay)).real
        need(min(row)>-1.e-14)
        return row[(p[None,:]-p[:,None])%L]
    return power


def rotations():
    worst=1.
    tests=0
    for L in [16,32,64,128,256]:
        n=L//2
        data=circle(L,.063)
        h=np.roll(np.arange(L),n)
        # The full time is 2n and the shifted one is n. Remove
        # a short marked band of r bonds at the same cut in both.
        for r in [0,n//8,n//4]:
            un=data(2*n-r)
            shifted=data(n-r)[:,h]
            G=data(r)
            need(np.min(shifted)>1.e-5/L)
            worst=min(worst,np.min(shifted/un))
            near((G*shifted).sum(),np.trace(data(n)[:,h]))
            near((G*un).sum(),np.trace(data(2*n)))
            # Include a factor of two rare, almost isolated populations.
            # The same shift now preserves both components. There is no
            # uniform thermal comparison to the vacuum on the rare ones.
            T,p=rare(n,2)
            A=np.linalg.matrix_power(T,2*n-r)
            B=np.linalg.matrix_power(T,n-r)
            need(np.min(B/A)>.17)
            rare_part=np.diag(np.linalg.matrix_power(T,2*n))
            need(sum(rare_part[1:])/sum(rare_part)>.16)
            if L>=64:
                need(sum(rare_part[1:])/sum(rare_part)>100*sum(p[1:]))
            tests+=1
    print(tests,"circle comparisons with fixed wells, least unnormalized ratio",worst)


def reference():
    rng=np.random.default_rng(512759)
    trials=0
    for L in [8,16,32,64]:
        n=L//2
        data=circle(L,.093)
        T,p=rare(n,1)
        A=np.kron(T,data(1))
        values,V=np.linalg.eigh(A)
        values=values[::-1].clip(0,1)
        V=V[:,::-1]
        early=max(1,n//2)
        theta=3*n//4
        H=np.concatenate([j*L+np.roll(np.arange(L),n) for j in [0,1]])
        D=(V*V)@(values**theta)
        R=sum(D)
        prob=D/R
        F=V/np.sqrt(prob[:,None])
        v=(V*(values**(theta/2)))/np.sqrt(D[:,None])
        near(np.sum(v*v,axis=1),np.ones(len(D)))
        near(F.T@(F*prob[:,None]),np.eye(len(D)))
        M=sum(values**early)
        for j in [1,2,4,8,len(v)//2]:
            tail=prob@np.sum(v[:,j:]**2,axis=1)
            need(tail<=M/R*(M/j)**((theta-early)/early)+1.e-11)
        for s in [n,2*n]:
            Q=np.linalg.matrix_power(A,s)/np.sqrt(prob[:,None]*prob[None,:])
            mapQ=R*(v*(values**(s-theta)))@v.T
            near(mapQ,Q)
            near(Q[:,H],R*(v*(values**(s-theta)))@v[H].T)
            need(min(Q.ravel())>=-1.e-9 and np.max(Q)<=R+1.e-9)
            for j in [2,4,8]:
                u=R*(v[:,:j]*(values[:j]**(s-theta)))@v[:,:j].T
                need(np.max(abs(Q-u))<=R*(M/j)**((s-theta)/early)+1.e-9)
        # Marginals of an unclosed band, before weighting the
        # complementary normal or shifted step.
        for s in [0,n//4,n]:
            K=np.linalg.matrix_power(A,s)/np.sqrt(prob[:,None]*prob[None,:])
            density=K@prob
            need(density**2@prob<=1+1.e-9)
            need(prob@density<=1+1.e-9)
            tests=rng.random(len(prob))<.18
            need(prob[tests]@density[tests]<=np.sqrt(sum(prob[tests]))+1.e-10)
            trials+=1
    print(trials,"reweighted Hilbert coordinate, spectral tail and band tests")


def columns():
    rng=np.random.default_rng(9526)
    count=0
    for L in [8,16,32,48,100]:
        for trial in range(15):
            T,v=rare(L//2,5,.73)
            x,Q=np.linalg.eigh(T)
            f=rng.normal(size=len(x))
            mat=Q.T@(f[:,None]*Q)
            R=sum(x**L)
            C1=np.linalg.matrix_power(T,L-1)
            cost=np.sum(T*C1*(f[:,None]-f[None,:])**2)
            cob=(x[:,None]-x[None,:])*(x[:,None]**(L-1)-x[None,:]**(L-1))
            near(cost,(cob*mat**2).sum())
            for a in [.01,.25,.5,.8,.99]:
                cut=(x[:,None]**L>=a)&(x[None,:]**L<a/2)
                need(np.all(cob[cut]>=a*a/(12*L)))
                need((mat[cut]**2).sum()<=12*L*cost/(a*a)+1.e-10)
                count+=1
            # Degenerate equal-energy matrix elements cost exactly zero.
            need(abs(cob[2,3])<1.e-18)
    print(count,"energy-cut column bounds and equal-energy foil")


if __name__=="__main__":
    well_foil()
    rotations()
    reference()
    columns()
