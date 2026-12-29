"""Verification of the facet identity and one-shell arithmetic, in unit quaternions."""
import numpy as np
from itertools import combinations
I=range(4)
D=np.eye(4,dtype=int)
pairs=list(combinations(I,2))
triples=list(combinations(I,3))
bits=((np.arange(16)[:,None]>>(3-np.arange(4)))&1)
flip=np.arange(16)[None]^(8>>np.arange(4)[:,None])
def dot(a,b):return (a*b).sum(-1)
def n(a):return dot(a,a)
def unit(a):return a/np.sqrt(n(a))[...,None]
def inv(a):return a*[1,-1,-1,-1]
def mul(a,b):return np.concatenate([(a[...,0]*b[...,0]-dot(a[...,1:],b[...,1:]))[...,None],
    a[...,0:1]*b[...,1:]+a[...,1:]*b[...,0:1]+np.cross(a[...,1:],b[...,1:])],axis=-1)
def rot(a,v):return v+2*np.cross(a[...,1:],a[...,0:1]*v+np.cross(a[...,1:],v))
def ok(a,b):np.testing.assert_allclose(a,b,rtol=2.e-11,atol=1.e-12)
def check(U):
    # U[i,x] points into the four-cube from x along i.
    for i in I:ok(U[i,flip[i]],inv(U[i]))
    def S(i,v):return rot(U[i],v[flip[i]])
    def P(i,j):
        return mul(mul(U[i],U[j,flip[i]]),inv(mul(U[j],U[i,flip[j]])))
    def p(i,j):return P(i,j)[:,1:]
    def facet(t):
        i,j,k=t
        # choose outward normals in the local axes issuing from each corner.
        # give them a common sign convention throughout by multiplying the local
        # plaquette by the orientation of the three coordinate axes there.
        chi=np.prod(1-2*bits[:,t],axis=1)[:,None]
        f=np.array([-chi*p(a,b)for a,b in ((j,k),(k,i),(i,j))])
        for l,a in enumerate(t):
            for h,c in enumerate(t):
                if l!=h:ok(S(c,f[l]),f[l])
        g=np.stack([S(a,v)for a,v in zip(t,f)])
        b=(f+g).sum(axis=0)
        O=n(f+g).sum(axis=0)
        B=n(b)
        R=sum(dot(v,b-S(a,b))for a,v in zip(t,f))
        # sum of all unnormalised contributions, divide at vertices of a facet
        k2=sum(n(sum(p(a,c)for c in t if a!=c))for a in t)
        r=next(a for a in I if a not in t)
        for h in [0,1]:
            J=bits[:,r]==h
            A=n(f[:,J]).sum()/4
            K=k2[J].sum()/2
            ok(K,4*A+(O-B-R)[J].mean())
            H=sum(np.sum(2*(1-P(a,c)[J,0])) for a,c in combinations(t,2))/4
            assert B[J].max()<=.75*H**2+1.e-12
            m=max(np.max(np.sqrt(n(p(a,c)[J])))for a,c in combinations(t,2))
            assert abs(R[J].mean())<=2*m*A+1.e-12
            assert K>=(4-2*m)*A-.5*H**2-1.e-12
        return (R+2*B/3).mean(),O.mean(),B.mean(),k2.sum()/2
    Y,O,B,k2=np.stack([facet(t)for t in triples]).sum(axis=0)
    u2=sum(n(p(i,j)).mean()for i,j in pairs)
    K=sum(n(sum(p(i,j)for j in I if j!=i)).sum()/2 for i in I)
    ok(k2,K+16*u2)
    ok(Y,8*u2-K/2+O-B/3)
    chord=sum(2*(1-P(i,j)[:,0]).mean() for i,j in pairs)
    return np.array([u2,K,Y,O,B,chord])
def frame():
    a=np.zeros((4,4,3),int)
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        a[i,3,i]=a[j,k,i]=1
        a[3,i,i]=a[k,j,i]=-1
    return a
def A0(w=12):
    s=1-2*bits
    return unit(np.stack([np.c_[np.repeat(w,16),s[:,i,None]*(s@frame()[:,i])]for i in I]))
if __name__=='__main__':
    rng=np.random.default_rng(210496)
    for size in [1.e-4,.01,.02,.05,.17,.4,1.,10.]:
        for k in range(6):
            v=rng.normal(size=(4,16,4))*size
            v[...,0]+=1
            for i in I:
                idx=bits[:,i]>0
                v[i,idx]=inv(v[i,flip[i,idx]])
            check(unit(v))
    print('48 random four-cubes')
    print('central',check(A0()))
