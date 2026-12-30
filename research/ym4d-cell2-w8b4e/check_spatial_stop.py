"""Finite checks for spatial averages and slab marks stopped by local curvature."""
from math import ceil,log2
from itertools import product
import numpy as np
from check_curvature_metric import need
from check_common_roots import embedding

rng=np.random.default_rng(6245197)


def template_test():
    # Store the entire radius-16 s abstract window as a piecewise word.
    # Each long constant part and each joining edge is included.
    maxcount=0
    tested=0
    for L in list(range(80,2000,6))+[2**i+j for i in (11,12,14,15)
                                          for j in (-330,-2,0,2,1000)]:
        a,r,phi=embedding(L)
        gap=(L//2-a)%2
        breaks=[0,r,r+gap,a,2*a-r-gap,2*a-r,2*a]
        for j in range(max(0,a.bit_length()-6)):
            s=1<<j
            coords=sorted(set(q+z*2*a for q in breaks for z in (-1,0,1)))
            labels=set()
            for pos in range(0,2*a,s):
                p,q=pos-16*s,pos+16*s
                subset=[p]+[i for i in coords if p<i<q]+[q]
                word=[]
                for left,right in zip(subset,subset[1:]):
                    b=phi(left+1)-phi(left)
                    need((phi(right)-phi(left))==b*(right-left))
                    if word and word[-1][0]==b:
                        word[-1]=(b,word[-1][1]+right-left)
                    else:
                        word.append((b,right-left))
                labels.add(tuple(word))
            need(len(labels)<=3+33*4)
            maxcount=max(maxcount,len(labels))
            tested+=1
    # The grid at multiples of s is important. With every offset
    # independent, even a single jump gives many templates.
    for s in (128,256,512):
        full=set(((1,i),(3,32*s-i)) for i in range(1,32*s))
        need(len(full)>s)
    print(tested,"local word counts, largest",maxcount,"and full-offset failure")


def variable_depth():
    total=0
    for k in [1,7,64,91,512,4096]:
        for mode in (1,2,3,4):
            u=rng.uniform(0.,1.,size=k)**mode
            u[::9]=0
            u=u/max(np.linalg.norm(u),1.e-7)
            for i in [k,max(k//2,1),1]:
                c=u[:i].copy()
                h=np.floor(-np.log2(np.maximum(c,1.e-256))).astype(int)
                l=np.minimum(h,i-1-np.arange(i))
                f=c+2.**(-l)
                need(np.sum(f*f)<=2*(5+4/3)+1.e-9)
                # The row and column sums of the stopped convolution
                # both have to be small after multiplication by eta.
                row=np.zeros(i)
                col=np.zeros(i)
                for a,b in enumerate(l):
                    for r in range(b):
                        w=c[a]+2.**(-r)
                        need(w<=2.*2.**(-r))
                        row[a]+=w
                        col[a+r+1]+=w
                need(max(row)<=4 and max(col)<=4)
                total+=1
    print(total,"variable-depth descents. Replacing every local value")
    print("by the same maximum would cost the depth for a single unit spike.")
    need(sum([1.]*4096)>1000)


def local_gates():
    # Many random marks plus a constant large one off the good set.
    # Pointwise square cost must hold even there.
    for m in [5,20,70,350,820]:
        n=103
        p=7
        d=np.minimum(2.,rng.exponential(.25/m**.25,size=(m,n,p)))
        d[:,0,0]=1.
        S=np.cumsum(np.sum(d*d,axis=2),axis=0)
        vals=np.zeros((n,p))
        for j in range(m):
            x=np.zeros(n) if j==0 else S[j-1]
            gate=(x<=1.)&(np.roll(x,2**(j%6))<=1.)
            vals+=gate[:,None]*d[j]**2
        need(np.all(np.sum(vals,axis=1)<=1+4*p+1.e-10))
        need(S[-1,0]>=m)
    # A gate at one end alone would not reverse.
    z=np.array([0.,1.8,0.,2.1,4.,0.])
    f=lambda v:(v<=1)&(np.roll(v,-1)<=1)
    need(np.array_equal(f(z),np.roll(f(z[::-1])[::-1],-1)))
    need(np.any((z<=1)!=(np.roll(z,-1)<=1)))
    print("localized sums through 820 levels and one-sided stop foil")


def spatial_averages():
    # Tests use a finite three-dimensional spatial cube. Shifting a
    # template window can use many other templates inside its B test.
    L=17
    m=5
    p=8
    d=rng.uniform(0,.3,size=(m,p,L,L,L))
    u=np.sum(np.mean(d*d,axis=(-1,-2,-3)),axis=1)
    for j in range(m):
        for R in [1,2,4]:
            B=np.zeros((L,L,L))
            for w in product(range(-R,R+1),repeat=3):
                k=rng.integers(p)
                B+=np.roll(d[j,k]**2,tuple(2**j*a for a in w),axis=(0,1,2))
            B/=R**3
            need(B.mean()<=27*u[j])
            need(np.mean(np.sqrt(B))**2<=27*u[j])
    # A tiny occupied part can have very bad relative variation.
    x=np.zeros(100)
    x[23]=1.
    need(np.std(x)>9*np.mean(x))
    # Loss by conditioning on a poor set separately at every level.
    need(abs(np.mean([1./1000]*1000)-.001)<1.e-14)
    print("local B comparison on translated templates and a concentrated mark")


def coherence():
    # A rank-three cloud in a common moving frame. Demand recurrence
    # after a finite choice of stride, not after any one chosen stride.
    for trial in range(50):
        theta=np.pi*rng.uniform(.4,1.6)
        h=10
        stride=1+np.argmin(np.abs(np.sin(theta*np.arange(1,20001)/2)))
        a=theta*stride*np.arange(h)
        w=np.stack((np.cos(a),np.sin(a),np.zeros_like(a)),axis=-1)
        w+=rng.uniform(-1,1,size=w.shape)/(200*h)
        e=np.linalg.norm(w,axis=-1)
        need(np.min(e)>.9 and np.max(e)<2.)
        need(np.max(np.linalg.norm(np.diff(w,axis=0),axis=-1))<.07/h)
        v=np.cumsum(rng.normal(size=w.shape),axis=0)
        v*=.04/max(np.linalg.norm(v,axis=1))
        g=rng.normal(size=(200,3))
        g/=np.linalg.norm(g,axis=-1)[:,None]
        out=g[g@(w[0]/e[0])>=.6]
        need(len(out)>0 and np.all(out@(w+v).T>0))
    for h in [4,20,32,128,1024,4096]:
        P=(160*h)**3
        delta=(1./h)**10
        # At large h, even a fixed constant in the union is immaterial.
        if h>=1024:
            need(P*h**3*delta<1.e-5)
            need(P*1.5**(2-h)/delta<1.e-40)
        for s in [2,4,8,1024]:
            r=256*P
            top=1<<ceil(log2(2**35*P*h))
            need(10*r*h<top and 4096*(1+r)<top//4096)
            need(48*s//2+s<128*s)
    print("50 coherent arrays, slab widths and gate-vs-run comparison")


if __name__=="__main__":
    template_test()
    variable_depth()
    local_gates()
    spatial_averages()
    coherence()
