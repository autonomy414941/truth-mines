"""Symmetric residual cells and endpoint marks. No Wilson sampling."""
import numpy as np
from check_curvature_metric import mul,unit,conj,need,near

rng=np.random.default_rng(82934013)
M=256

def coordinate(x,a,r):
    # abstract period a, extra r unit intervals centered at a/2
    q,i=divmod(x,a)
    l=(a-r)//2
    return q*(a+r)+i+min(max(0,i-l),r)

def geometry():
    count=0
    words=0
    for j in list(range(1,9))+[12,36,85]:
        s=2**j
        for r in (range(0,2*s,2) if s<=256 else [0,2,s-2,s,s+2,2*s-2]):
            for D in [520,554,1034,2080]:
                a=D*s
                L=a+r
                need(D==2*(L//(2*s)))
                u=(D-M)*s//2
                d=M*s+r
                full=lambda x: coordinate(x,a,r)
                cell=lambda x: coordinate(x,M*s,r)
                need(full(a//2)==L//2 and cell(M*s//2)==d//2)
                need(full(u)==u and full(u+M*s)==u+d)
                for k in [-2*a,-1,1,s,2*s,a//2,(a-r)//2,(a+r)//2,a-1]:
                    need(full(-k)==-full(k) and full(k+a)==full(k)+L)
                    need(full(k+1)-full(k) in [1,2])
                for k in [-16*s,-1,0,1,16*s,M*s//2-6*s,M*s//2,
                          M*s//2+6*s,(M*s-r)//2,(M*s+r)//2,
                          M*s-16*s,M*s,M*s+16*s]:
                    need(cell(k)==full(u+k)-u)
                    need(cell(k+M*s)==cell(k)+d and cell(-k)==-cell(k))
                # Even stride, cuts through centers of unmarked cells.
                for stride in [2,4,128,260,5000]:
                    mid=M*s//2
                    left=mid-stride*M*s//2
                    right=mid+stride*M*s//2
                    need(cell(right)-cell(left)==d*stride)
                    need(cell(right)+cell(left)==d)
                    need(left<-64*s and right>M*s+64*s)
                    need(left%(M*s)==mid and right%(M*s)==mid)
                    need(cell(left+6*s)-cell(left)>=6*s)
                count+=1
                if D!=520:
                    continue
                for k in sorted(set([0,max(j-1,0),j])):
                    w=1<<k
                    roots=set()
                    for edge in [(a-r)//2,(a+r)//2]:
                        roots.update(range(edge//w-18,edge//w+19))
                    seen=set()
                    for root in roots:
                        x=root*w-16*w
                        y=x+32*w
                        l=(a-r)//2
                        e=min(max(l,x),y)
                        f=min(max(l+r,x),y)
                        seen.add((e-x,f-e,y-f) if r and e<f else (32*w,0,0))
                    need(len(seen)<=2+2*33)
                    words=max(words,len(seen))
    # Odd detour cannot be centered on an abstract vertex.
    need(all(sum(v+v[::-1])%2==0 for v in [[1,1,2],[1,2,1,1]]))
    # A one-sided detour violates reversal. With a constant shift the
    # total length alone cannot detect this error.
    w=[1]*256
    w[16]=w[17]=2
    need(w[15:20]!=w[::-1][15:20] and sum(w)==sum(w[::-1]))
    print(count,"residual embeddings, largest template count",words)

def ad(q,v):
    return mul(mul(q,v),conj(q))

def marks():
    n=3000
    Q=lambda:unit(rng.normal(size=(n,4)))
    A,B,C,V,W=Q(),Q(),Q(),Q(),Q()
    f=lambda a,b,c,v,w:(mul(mul(b,a),c),ad(b,ad(a,w)-v))
    R,e=f(A,B,C,V,W)
    S,g=f(conj(A),conj(C),conj(B),W,V)
    near(S,conj(R))
    near(g,-ad(conj(R),e))
    # Without transporting to the left boundary the identity fails.
    wrong=ad(conj(A),V)-W
    need(np.linalg.norm(wrong+ad(conj(R),ad(A,W)-V))>30)
    # A pure-imaginary plaquette test alone misses the central sign.
    i=np.array([0.,1.,0.,0.])
    j=np.array([0.,0.,1.,0.])
    near(mul(ad(i,j),conj(j)),np.array([-1.,0.,0.,0.]))
    near(np.linalg.norm(ad(i,j)-j),2)
    # Normalized within each segment, no commutativity is assumed.
    for steps in [1,2,10,99]:
        start=Q()
        cur=start
        H=np.tile(np.array([1.,0.,0.,0.]),(n,1))
        s=np.zeros_like(H)
        for k in range(steps):
            x=Q()
            nex=Q() if k+1<steps else start
            s+=ad(H,ad(x,nex)-cur)
            H=mul(H,x)
            cur=nex
        near(s,ad(H,start)-start)
    print("3000 reversed transported marks, central-sign foil and holonomy sums")

def pair_checks():
    # Mirror swaps the two halves, reverses the marked cell and
    # transposes the preceding and following scalar tests.
    count=0
    for stride in range(2,18,2):
        for _ in range(20):
            N=3*stride+1
            A=unit(rng.normal(size=(N,4)))
            V=unit(rng.normal(size=(N+1,4)))
            E=ad(A,V[1:])-V[:-1]
            def walk(A):
                result=np.array([1.,0.,0.,0.])
                for x in A:
                    result=mul(result,x)
                return result
            def scalar(a,e,i):
                return e[i]@ad(walk(a[i:i+stride]),e[i+stride])
            G=[scalar(A,E,q*stride) for q in range(3)]
            B=conj(A[::-1]); W=V[::-1]
            D=ad(B,W[1:])-W[:-1]
            near(np.array(G[::-1]),[scalar(B,D,q*stride) for q in range(3)])
            # Split the middle unmarked cell at random.
            shift=stride+stride//2
            u=unit(rng.normal(size=4))
            v=mul(conj(u),A[shift])
            X=ad(conj(mul(walk(A[stride:shift]),u)),E[stride])
            Y=ad(mul(v,walk(A[shift+1:2*stride])),E[2*stride])
            XR=ad(conj(mul(walk(B[stride:shift]),conj(v))),D[stride])
            near(XR,-Y)
            near(X@Y,G[1])
            count+=1
    print(count,"weighted pair reversals")
    # Gram test with equality at 8, failure of the all-nonpositive
    # alternative for 9. Small positive errors are admissible in tests.
    Z=np.vstack((np.eye(4),-np.eye(4)))
    need(np.max(Z@Z.T-np.eye(8))==0)
    for j in range(512):
        U=unit(rng.normal(size=(9,4)))
        if j==0:
            U[:8]=Z
        G=U@U.T
        near((G**2).sum(),((U.T@U)**2).sum())
        need((G**2).sum()>=81/4-1.e-10)
        need((G**2).sum()<=18+2*np.maximum(G-np.eye(9),0).sum()+1.e-10)
        need(np.max(G-np.eye(9))>=1/64-1.e-10)
    # Vanishing of plain means cannot replace the positive-part
    # weights. The two outcomes can cancel.
    d=np.array([1.,-1.])
    need(d.mean()==0 and (d*np.maximum(d,0)**2).mean()>.4)
    print("512 Gram arrays, eight-vector equality and unweighted foil")

def scales():
    for h in [4,18,100,1000,5000,100000,10**8]:
        P=(160*h)**3
        base=(1<<35)*P*h
        D=1<<((base-1).bit_length())
        for s in [2,32,2**47,2**145]:
            L=D*s+2*s-2
            d=(M+2)*s
            need(52*d+96*s<L//64)
            need(4096*(1+256*(160*h)**3)*s<L//4096)
        if h>=100000:
            need(4*np.log(float(D))+np.log(float(P))-(h-2)*np.log(1.5)<-100)
    print("symmetric cuts, widths and the uniform-square cost")

if __name__=='__main__':
    geometry()
    marks()
    pair_checks()
    scales()
