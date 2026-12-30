"""Finite-difference fibers for Wilson subdivision.

The positive directions are 0,1,2. Each pair of paths has the same
signed shift but independent connector orders at its ends. Work with
quaternion multiplication, not its infinitesimal approximation.
"""
from itertools import product,permutations
from math import factorial,pi
from functools import lru_cache
import numpy as np
from check_curvature_metric import mul, conj, unit, need, near, pure, im, n2

rng=np.random.default_rng(42531)


def act(x,v,y):
    return mul(mul(x,v),conj(y))


def plus(x,j):
    return np.roll(x,-1,axis=j)


def coboundary(x,g,y):
    d=g.ndim-1
    return np.stack([g-act(x[...,j,:],plus(g,j),y[...,j,:]) for j in range(d)],axis=d)


def random_links(n,d,eps):
    a=pure(eps*rng.normal(size=(n,)*d+(d,3)))
    a[...,0]=1
    return unit(a)


def paths(d,i,fast=False):
    # Signed directions here start at +/-1, zero pads the rows.
    rows=[]
    weight=[]
    for z in product((-1,0,1),repeat=d):
        v=tuple(a*(j+1) for j,a in enumerate(z) if a)
        n=len(v)
        coeff=2.**(-d-n)
        orders=list(permutations(v))
        for l in orders:
            for r in ([l] if fast else orders):
                row=(0,)*(d-n)+l+(i+1,)*2+tuple(-x for x in r[::-1])+(0,)*(d-n)
                rows.append(row)
                weight.append(coeff/(factorial(n)*(1 if fast else factorial(n))))
    need(abs(sum(weight)-1)<1.e-13)
    return np.array(rows),np.array(weight)


@lru_cache(maxsize=12)
def table(sizes,i,fast=False):
    # Flat indices of the positive edge touched at each step, weighted paths.
    d=len(sizes)
    walks,w=paths(d,i,fast)
    shape=tuple(k//2 for k in sizes)
    origin=2*np.indices(shape).reshape(d,-1).T
    pos=origin[:,None,:]+np.zeros((1,len(w),d),dtype=int)
    steps=[]
    sites=None
    for a,q in enumerate(walks.T):
        if a==d:
            sites=np.ravel_multi_index(tuple(pos.transpose(2,0,1)),sizes,mode="wrap")
        j=np.maximum(0,abs(q)-1)
        delta=np.sign(q)[:,None]*np.eye(d,dtype=int)[j]
        advance=pos+delta
        edge=np.minimum(pos,advance)
        index=np.ravel_multi_index(tuple(edge.transpose(2,0,1)),sizes,mode="wrap")*d+j
        steps.append((np.sign(q),index))
        pos=advance
    need(np.all(pos==origin[:,None,:]+2*np.eye(d,dtype=int)[i]))
    return w,steps,sites


def sum_pre(a,b,steps,d):
    f=np.array([1.,0,0,0])
    g=f.copy()
    ptr=[]
    for t,(sg,ix) in enumerate(steps):
        x=a[ix].copy()
        y=b[ix].copy()
        for p in (x,y):
            p[:,sg==0]=[1.,0,0,0]
            p[:,sg<0,1:]*=-1
        F=mul(f,x)
        G=mul(g,y)
        ptr.append((np.where((sg<0)[:,None],F,f),np.where((sg<0)[:,None],G,g)))
        f,g=F,G
        if t+1==d:
            initial=f,g
    return f,g,ptr,initial


def pair(a,b,w):
    sizes=a.shape[:-2]
    d=len(sizes)
    small=tuple(k//2 for k in sizes)
    V=np.empty(small+(d,4))
    W=V.copy()
    ja=np.zeros_like(a.reshape(-1,4))
    ta=np.zeros_like(ja)
    for i in range(d):
        ww,steps,sites=table(sizes,i)
        p,q,ptr,initial=sum_pre(a.reshape(-1,4),b.reshape(-1,4),steps,d)
        def average(x):
            return np.sum(x*ww[:,None],axis=1,keepdims=True)
        m,n=average(p),average(q)
        y=unit(m)
        z=unit(n)
        V[...,i,:]=y.reshape(small+(4,))
        W[...,i,:]=z.reshape(small+(4,))
        if i==0:
            # Bind the intermediate variables to this iteration.
            from functools import partial
            def transfer(g,initial,sites,ww):
                c=act(initial[0],g.reshape(-1,4)[sites],initial[1])
                return np.sum(c*ww[:,None],axis=1).reshape(small+(4,))
            send=partial(transfer,initial=initial,sites=sites,ww=ww)
        u=w[...,i,:].reshape(-1,1,4)
        den=np.linalg.norm(m,axis=-1,keepdims=True)+np.linalg.norm(n,axis=-1,keepdims=True)
        raw=(mul(mul(u,z),conj(q))+mul(mul(p,conj(y)),u))/den
        start=raw-u
        end=raw-act(p,act(conj(y),u,conj(z)),q)
        for t,((sg,ix),(f,g)) in enumerate(zip(steps,ptr)):
            c=start if t<d else (end if t>=d+2 else raw)
            def add(field,v):
                y=act(conj(f),v,conj(g))*(ww*sg)[:,None]
                np.add.at(field,ix.ravel(),y.reshape(-1,4))
            add(ja,c)
            if d<=t<d+2:
                add(ta,u)
    return V,W,ja.reshape(a.shape),ta.reshape(a.shape),send


def curv(x,i,j):
    a=mul(x[...,i,:],plus(x[...,j,:],i))
    b=mul(x[...,j,:],plus(x[...,i,:],j))
    return pure(im(mul(a,conj(b))))


def phi(x,y,u):
    v=0.
    for i in range(x.shape[-2]):
        for j in range(i+1,x.shape[-2]):
            a=curv(x,i,j)
            b=curv(y,i,j)
            q=u[...,j,:]
            v+=np.sum(u[...,i,:]*(mul(a,q)-mul(q,b)))/2
    return v


def trial():
    for d,n in [(2,6),(2,12),(3,4),(3,6),(3,8)]:
        for eps in [0.,.025,.2]:
            a=random_links(n,d,eps)
            b=random_links(n,d,eps*1.4)
            g=rng.normal(size=(n,)*d+(4,))
            u=rng.normal(size=(n//2,)*d+(d,4))
            x,y,j,t,send=pair(a,b,u)
            c=coboundary(a,g,b)
            h=send(g)
            C=coboundary(x,h,y)
            near(np.sum(u*C),np.sum(c*j))
            need(2**(d-2)*n2(t)<=n2(u)+1.e-10)
            if eps==0:
                near(j,t)
            if eps==.2:
                need(np.linalg.norm(j-t)>.02)
                need(np.max(abs(np.linalg.norm(send(unit(g)),axis=-1)-1))>.2)
            # Jensen variance in the unnormalized site mean.
            ones=np.zeros_like(g)
            ones[...,0]=1
            delta=1-np.sum(send(ones)**2,axis=-1)
            need(np.min(delta)>-1.e-12)
            need(np.sum(delta)<=10*n2(coboundary(a,ones,b))+1.e-10)
    print("15 finite-pair, column contraction, flat identity and frame variance tests")


def torus(n,d,sgn=1):
    sizes=(n,n)+((2,) if d==3 else ())
    x,y=np.indices(sizes)[:2]
    B=sgn*2*pi/n**2
    p=np.zeros(sizes+(d,))
    p[...,0]=-B*y
    p[...,1]=B*n*x*(y==n-1)
    a=np.stack((np.cos(p),0*p,0*p,np.sin(p)),axis=-1)
    b=np.zeros_like(a)
    b[...,0]=1
    return a,b,B


def probe(n,d,pol):
    # Left fiber charge one, right field flat.
    a,b,B=torus(n,d)
    size=tuple(k//2 for k in a.shape[:-2])
    x,y=2*np.indices(size)[:2]
    z=sum(np.exp(1j*B*n*m*x-.5*B*(y-n*m)**2) for m in range(-5,7))
    u=np.zeros(size+(d,4))
    u[...,0,0]=z.real
    u[...,0,3]=z.imag
    u[...,1,0]=pol*z.imag
    u[...,1,3]=-pol*z.real
    u/=np.linalg.norm(u)
    x,y,j,t,_=pair(a,b,u)
    sig=2**(d-2)
    right=phi(x,y,u)
    left=sig*phi(a,b,j)
    raw=(sig*n2(j)-n2(u))/B
    fitted=(sig*n2(j)-sig*n2(t))/(right-left)
    change=raw+4/3*(left-right)/B
    print(n,d,pol,"coefficient, bare, adapted",*(round(float(a),7) for a in (fitted,raw,change)))
    need(change<0)
    return np.array([fitted,raw,change]),j,t


def magnetic():
    for pol in (1,-1):
        for n in [8,16]:
            two,j2,t2=probe(n,2,pol)
            three,j3,t3=probe(n,3,pol)
            # Fine sublattices can carry opposite corrections even for
            # constant input in z, including the first two orientations.
            # They add O(B^2) to the squared norm.
            near(j2,j3[:,:,:,0:2].sum(axis=2))
            for r in range(2):
                near(t2,2*t3[:,:,r,:2])
            near(j3[:,:,0,2],-j3[:,:,1,2])
            near(t3[:,:,:,2],0)
            B=2*pi/n**2
            excess=n2(j3[:,:,0]-j3[:,:,1])
            near(three[1]-two[1],excess/B)
            print("sublattice excess / B^2",round(float(excess/B**2),6))
            need(np.max(abs(two-three)) < 4./n**2)
        for n in [32,64,128]:
            (a,raw,c),_,_=probe(n,2,pol)
        need(abs(a-4/3)<.002)
        if pol==1:
            need(raw>.3)


if __name__=="__main__":
    trial()
    magnetic()
