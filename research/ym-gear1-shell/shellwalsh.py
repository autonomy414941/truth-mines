"""Direct signed plaquette Laplacian and coefficient projection.
Python + NumPy for the algebra. The patch test uses shell192.py and shell640.py.
"""
import itertools as it
import numpy as np
from numpy.linalg import norm
def unit(x):
    return x/norm(x,axis=-1,keepdims=True)
def mul(a,b):
    return np.concatenate([a[...,:1]*b[...,:1]-(a[...,1:]*b[...,1:]).sum(axis=-1,keepdims=True),
        a[...,:1]*b[...,1:]+a[...,1:]*b[...,:1]+np.cross(a[...,1:],b[...,1:])],axis=-1)
def inv(a):
    return a*[1,-1,-1,-1]
def adj(a,v):
    return v+2*np.cross(a[...,1:],a[...,:1]*v+np.cross(a[...,1:],v))
def dot(a,b):
    return np.sum(a*b,axis=-1)
def sq(a):
    return np.sum(a*a,axis=-1)
def almost(a,b,name):
    a,b=np.asarray(a),np.asarray(b)
    if not np.allclose(a,b,atol=1.e-11,rtol=1.e-10):raise ArithmeticError((name,np.max(abs(a-b))))
I=range(4)
pairs=list(it.combinations(I,2))
triples=list(it.combinations(I,3))
E=list(it.product((-1,1),repeat=4))
sg=np.array(E).T[:,:,None,None]
def signs(W):
    return np.prod(sg[list(W)],axis=0) if W else np.ones_like(sg[0])
def sub(P):
    return [w for n in range(len(P)+1) for w in it.combinations(P,n)]
def system(raw):
    shape=raw.shape[1:-1]
    n=int(np.prod(shape)); idx=np.arange(n).reshape(shape)
    U=raw.reshape(4,n,4)
    pos=[np.roll(idx,-1,i).ravel() for i in I]
    neg=[np.roll(idx,1,i).ravel() for i in I]
    w=[np.where(sg[i]==1,U[i],inv(U[i,neg[i]])) for i in I]
    loc=[np.where(sg[i,:,:,0]==1,pos[i],neg[i]) for i in I]
    a=np.arange(16)[:,None]
    def der(i,z):return sg[i]*(adj(w[i],z[a,loc[i]])-z)
    def lap(z):
        return sum(2*z-adj(U[i],z[:,pos[i]])-adj(inv(U[i,neg[i]]),z[:,neg[i]]) for i in I)
    def avg(i,z):
        return .5*(z+z[np.arange(16)^(8>>i)])
    V={}
    for i,j in pairs:
        p=mul(mul(w[i],w[j][a,loc[i]]),inv(mul(w[j],w[i][a,loc[j]])))
        V[i,j]=sg[i]*sg[j]*p[...,1:]
        V[j,i]=-V[i,j]
    rho=[sum(avg(i,sg[i]*V[i,j]) for i in I if i!=j) for j in I]
    B={}
    for i,j,k in it.permutations(I,3):
        B[i,j,k]=der(i,V[j,k])+der(j,V[k,i])+der(k,V[i,j])
    M={};force={}
    for i,j in pairs:
        b=sum(avg(k,sg[k]*B[k,i,j]) for k in I if k not in (i,j))
        force[i,j]=2*(der(i,rho[j])-der(j,rho[i]))
        M[i,j]=lap(V[i,j])+force[i,j]
        almost(M[i,j],-2*b,"off-shell Laplacian")
    def project(data,words):
        return {(p,t):np.mean(signs(t)*data[p],axis=0) for p in words for t in sub(p)}
    return project(V,pairs),project(M,pairs),project(B,triples),rho,force,V,lap
def cosign(A):
    return (-1)**sum(i>j for i,j in it.combinations(A,2))
def projectors(z):
    # Exact combinatorial row matrix follows from the exterior incidence.
    W=list(it.combinations(I,3-z))
    for w in W:
        P=[a for a in I if a not in w]
        c=list(it.combinations(P,z))
        r=list(it.combinations(P,z-1))
        K=np.zeros((len(r),len(c)),int)
        for t,q in enumerate(c):
            for j in range(z):
                K[r.index(q[:j]+q[j+1:]),t]=(-1)**j
        v=(-1)**np.arange(z+1)
        assert np.array_equal(K.T@K+np.outer(v,v),(z+1)*np.eye(z+1,dtype=int))
def verify(raw,mark=None):
    V,M,B,rho,force,A,lap=system(raw)
    for z in range(1,4):
        projectors(z)
        for w in it.combinations(I,3-z):
            P=[a for a in I if a not in w]
            c=list(it.combinations(P,z))
            r=list(it.combinations(P,z-1))
            def get(q,D):return cosign(q+w)*D[tuple(sorted(q+w)),q]
            b=np.array([get(q,B) for q in c])
            y=np.array([get(q,M) for q in r])
            u=sum((-1)**j*v for j,v in enumerate(b))
            almost(sq(y).sum(0)+4*sq(u),4*(z+1)*sq(b).sum(0),"local Parseval")
    def chis(P):
        a=np.array([P[x,()] for x in pairs])
        t=sum(sq(z) for (p,s),z in P.items() if s)
        return np.array([sq((a[:3]+k*a[5:2:-1]*np.array([1,-1,1])[:,None,None])).sum(0)/2+t/2
                        for k in (1,-1)])
    def projections(D,l):
        z=np.array([sum(sq(y) for (p,s),y in D.items() if len(s)==j) for j in range(l)])
        return z
    q=projections(M,3)
    b=projections(B,4)
    r=projections(V,3)
    h=chis(V)
    g=chis(M)
    almost(h.sum(0),r.sum(0),"input chiral")
    almost(g.sum(0),q.sum(0),"output chiral")
    assert np.all(q<=np.arange(8,17,4)[:,None]*b[1:]+1e-11)
    if not mark:return
    ns=np.ravel_multi_index(tuple(np.array(mark).T),raw.shape[1:-1],mode="wrap")
    for x in force.values():
        assert np.max(abs(x[:,ns]))<1e-7
    print('vertices',len(ns),'B',b[:,ns].sum(1).round(6),'source',q[:,ns].sum(1).round(6))
    signed=sum(dot(M[p,()],V[p,()]) for p in pairs)
    core=tuple([np.zeros((2,len(signed))) for k in range(2)])
    for D,v in zip((V,M),core):
        for i,(j,k) in enumerate(pairs[:3]):
            x=D[(j,k),()]
            y=(-1)**i*D[pairs[5-i],()]
            p=V[(j,k),()]
            t=(-1)**i*V[pairs[5-i],()]
            v[0]+=dot(x+y,p+t)/2
            v[1]+=dot(x-y,p-t)/2
    almost(core[1].sum(0),signed,"chiral work")
    work=core[1]+sum(dot(V[p,s],v) for (p,s),v in M.items() if s)/2
    print('work',work[:,ns].sum(1).round(6),'cost divided by h^3',
          (work[:,ns]/h[:,ns]**1.5).min(1).round(6),(work[:,ns]/h[:,ns]**1.5).max(1).round(6))
    rr=np.sqrt(h)
    shp=raw.shape[1:-1]
    nbr=sum(np.roll(rr.reshape((2,)+shp),s,axis=i+1).reshape(rr.shape) for i in I for s in (-1,1))
    r=((8*rr-nbr)[:,ns]/h[:,ns])
    print('Lh/h^2',r.min(1).round(8),r.max(1).round(8))
    return V,M,B,q,h,work,ns
def patch(second=False):
    from shell192 import links
    if second:
        import shell640 as H
        g,_=H.build(H.root())
        U={(a,b):g(a,b)for x,y in H.table for a,b in [(x,y),(y,x)]}
    else:U=links()[0]
    L=8 if second else 6
    raw=np.zeros((4,L,L,L,L,4));raw[...,0]=1
    for (x,y),v in U.items():
        if y<x:continue
        i=next(i for i in I if x[i]!=y[i])
        raw[(i,)+x]=list(map(float,v))
    return raw,[x for x in it.product(range(-1,3),repeat=4)if sum(max(0,-z,z-1)for z in x)<int(second)]
if __name__=='__main__':
    rng=np.random.default_rng(720)
    for a in (.015,.3,4.0):
        raw=rng.normal(size=(4,4,4,4,4,4))*a
        raw[...,0]+=1
        verify(unit(raw))
    print('random checks passed')
    import sys
    if '--patch' in sys.argv:verify(*patch(True))
