"""Finite random audit on a periodic lattice. All local algebra before stationarity."""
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
def trial(s,seed,L=4):
    rng=np.random.default_rng(seed)
    n=L**3
    # shape (vertex*octant, ..., color).
    raw=rng.normal(size=(3,L,L,L,4))*s
    raw[...,0]+=1
    raw=unit(raw)
    cyc=[(0,1,2),(1,2,0),(2,0,1)]
    V=np.arange(n*8).reshape((L,L,L)+(2,)*3)
    ix=np.indices(V.shape).reshape(6,-1)
    sg=1-2*ix[3:]
    xyz=ix[:3]
    g=[];flip=[];move=[];back=[]
    for i in range(3):
        j=ix.copy();j[3+i]^=1
        flip.append(V[tuple(j)])
        j=ix.copy();j[i]=(j[i]-sg[i])%L
        back.append(V[tuple(j)])
        j[i]=(ix[i]-1)%L
        g.append(np.where(sg[i,:,None]==1,raw[i][tuple(xyz)],inv(raw[i][tuple(j[:3])])))
        j[i]=(ix[i]+sg[i])%L
        move.append(V[tuple(j)])
    def S(i,a):
        return adj(g[i],a[flip[i][move[i]]])
    def N(i,a):return (a-S(i,a))/2
    sig=sg[:,:,None]
    p=[mul(mul(g[j],g[k][move[j]]),inv(mul(g[k],g[j][move[k]]))) for i,j,k in cyc]
    prime=[mul(mul(g[i],p[i][move[i]]),inv(g[i])) for i in range(3)]
    for i,j,k in cyc:
        almost(mul(mul(p[i],inv(prime[k])),p[j]),mul(mul(prime[j],inv(p[k])),prime[i]),"word")
    v=[p[i][:,1:]*sig[j]*sig[k] for i,j,k in cyc]
    vp=[S(i,v[i]) for i in range(3)]
    for i,j,k in cyc:
        almost(S(j,v[i]),v[i],"parallel-j")
        almost(S(k,v[i]),v[i],"parallel-k")
    c=[q[:,:1] for q in p]
    b=sum(sig[i]*(vp[i]-v[i])for i in range(3))
    B=sq(b).sum()
    O=sum(sq(v[i]-vp[i]).sum()for i in range(3))
    a=[sig[i]*np.cross(v[j],v[k])for i,j,k in cyc]
    Q=sum(sq(x).sum()for x in a)
    M=sum((sq(v[j])*sq(v[k])).sum()for i,j,k in cyc)
    I=div=0.
    for i,j,k in cyc:
        x=sig[j]*(v[k][flip[j]]-v[k])
        y=sig[k]*(v[j][flip[k]]-v[j])
        I+=(sq(x)+sq(y)).sum()
        div+=sq(x-y).sum()
        Ni=N(i,b)
        rhs=sig[i]*(c[k]*np.cross(vp[j],v[k])+c[j]*np.cross(v[j],vp[k]))
        rhs-=sig[j]*np.cross(v[k],np.cross(v[k],vp[j]))+sig[k]*np.cross(v[j],np.cross(v[j],vp[k]))
        almost(Ni,rhs,"Ni b")
        almost(N(i,a[i]),a[i],"anti")
        left=dot(a[i],a[j]).sum()
        right=dot(N(j,a[i]),N(i,a[j])).sum()+dot(a[i],N(i,N(j,a[j]))-N(j,N(i,a[j]))).sum()
        almost(left,right,"cross")
    cub=-4*(sum(c).ravel()*dot(v[0],np.cross(v[1],v[2]))).sum()
    quar=-4*sum(dot(a[i],a[j]).sum()for i,j,k in cyc)
    am=[(c[i]+prime[i][:,:1])/2 for i in range(3)]
    bm=[(c[i]-prime[i][:,:1])/2 for i in range(3)]
    U=[(v[i]+vp[i])/2 for i in range(3)]
    Z=[(v[i]-vp[i])/2 for i in range(3)]
    T=[sig[i]*am[i]*(np.cross(U[j],U[k])-np.cross(Z[j],Z[k])/3)for i,j,k in cyc]
    m=max(np.sqrt(sq(q)).max()for q in v)
    R=0.
    for i,j,k in cyc:
        h=sig[i]*sig[j]*sig[k]
        r,u,t=[U[l]*sig[l]*h for l in (i,j,k)]
        d,e,w=[Z[l]*sig[l]*h for l in (i,j,k)]
        x=-2*d
        def inner(u,v):
            return dot(u,v)[:,None]
        R+=h*(-2*bm[i]*(np.cross(e,t)+np.cross(u,w))/3
             +(1-am[j]*am[k]-inner(u,t))*x
             +(-2*bm[i]*(am[j]*t+am[k]*u)+inner(x,u)*t+inner(x,t)*u)/3
             -2*d*(bm[j]*bm[k]+inner(e,w))/3)
    almost(b,2*sum(T)+R,"expansion")
    def check(x,y):
        if x>y*(1+1e-10)+1e-12:raise ArithmeticError((x,y))
    check(sum(sq(N(i,b)).sum()for i in range(3)),4*Q)
    check(sum(sq(q).sum()for q in T),M)
    check(sum(sq(q-N(i,q)).sum()for i,q in enumerate(T)),m*m*M)
    check(abs(quar),2*m*Q+m*m*O)
    if m<=.0685 and min(q.min()for q in c)>=0:
        check(np.sqrt(sq(R).sum()),6.5*m*m*np.sqrt(O))
        check(B+abs(quar),4.83*M+.012*O)
    if seed%10==0:print('D-K2-B-H3,H4',I+O-div-B-cub,quar,'B/4M',B/(4*M),'Q/M',Q/M)
    almost(I+O-div-B-cub,quar,"off-shell")
if __name__=="__main__":
    for j,s in enumerate([.0001,.002,.005,.008,.03,.1,.25,.5,1,100]):
        for t in range(10):
            trial(s,10*j+t,3+(t%3))
    print("100 passed")
