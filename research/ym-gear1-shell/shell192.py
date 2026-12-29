"""A one-shell exact stationary construction. Run with python-flint and assertions."""
from flint import arb as R,ctx
from itertools import product,combinations,permutations
ctx.prec=155
I=range(4)
E=list(product(range(2),repeat=4))
pairs=list(combinations(I,2))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(*args):return tuple(map(sum,zip(*args)))
def sc(s,a):return tuple(s*x for x in a)
def sub(a,b):return add(a,sc(-1,b))
def sq(a):return dot(a,a)
def inv(a):return a[0],-a[1],-a[2],-a[3]
def mul(a,b):
    w,x,y,z=a;q,p,u,v=b
    return w*q-x*p-y*u-z*v,w*p+x*q+y*v-z*u,w*u+y*q+z*p-x*v,w*v+z*q+x*u-y*p
def unit(v):return sc(1/R(sq(v)).sqrt(),v)
def trig(v):return ((1-R(sq(v))).sqrt(),*v)
def turn(a,v):return mul(mul(a,(0,*v)),inv(a))[1:]
def flip(x,i):return x[:i]+(1-x[i],)+x[i+1:]
def nxt(x,i,h=1):return x[:i]+(x[i]+h,)+x[i+1:]
def side(x,i):return 1-2*x[i]
def out(x,i):return 1 if x[i]>=1 else -1
def off(x,i):return nxt(x,i,out(x,i))
def check(a,b=0):
    e=a-b
    assert abs(e)<R('1e-24') and 0 in R(e),e
def zcheck(v):
    for a in v:check(a)
def odd(z):return sum(a>b for j,a in enumerate(z)for b in z[j+1:])%2
T={}
for i in range(3):
    u=tuple(R(int(j==i))for j in range(3))
    j,k=(i+1)%3,(i+2)%3
    T[i,3]=T[j,k]=u
    T[3,i]=T[k,j]=sc(-1,u)
def colors(x,i,j):
    k,l=[k for k in I if k not in (i,j)]
    if (odd([i,j,k,l])+sum(x))%2:k,l=l,k
    return [sc(side(x,i)*side(x,h),T[i,h])for h in (j,k,l)]
def links(w=12,theta=R(3)/5,z=('-0.069386','-0.0270836','-0.0251519'),a='0.1297633'):
    z=tuple(map(R,z))
    a=R(a)
    U={}
    def put(x,i,t,q):
        y=nxt(x,i,t)
        zcheck(sub(mul(q,inv(q)),(1,0,0,0)))
        if (x,y) in U:zcheck(sub(U[x,y],q))
        U[x,y]=q;U[y,x]=inv(q)
    def face(x,i,j,t,h):
        y=nxt(x,i,t);v=nxt(x,j,h);u=nxt(y,j,h)
        return mul(mul(U[x,y],U[y,u]),inv(mul(U[x,v],U[v,u])))
    one=(R(1),R(0),R(0),R(0))
    s=side;d=out
    # The old patch in radial gauge.
    for x in E:
        for i in I:
            v=add(*(sc(s(x,i)*s(x,j),T[j,i])for j in I if j!=i))
            put(x,i,s(x,i),unit((w,*v)))
            put(x,i,d(x,i),one)
    X={};rn={};rt={};L={}
    for x in E:
        for k in I:
            A=U[x,flip(x,k)]
            P={i:face(x,k,i,s(x,k),s(x,i))[1:]for i in I if i!=k}
            b=sc(R(1)/3,add(*P.values()))
            for i in P:
                v=add(sc(theta,P[i]),sc(1-theta,b))
                X[x,k,i]=mul(trig(v),A)
                put(off(x,i),k,s(x,k),X[x,k,i])
    for x in E:
        for i in I:
            rn[x,i]=add(*(face(x,i,k,d(x,i),s(x,k))[1:]for k in I if k!=i))
            for k in I:
                if k==i:continue
                rt[x,k,i]=add(*(face(off(x,i),k,j,s(x,k),s(x,j))[1:]for j in I if j!=k))
                # A dual multiplier at a tangential link, projected under edge reversal
                raw=lambda v:add(*(sc(t,e)for t,e in zip(z,colors(v,k,i))))
                lam=sc(R(1)/2,sub(raw(x),turn(X[x,k,i],raw(flip(x,k)))))
                L[x,k,i]=mul((1,*lam),X[x,k,i])
    Y={}
    for x in E:
        for i in I:put(off(x,i),i,d(x,i),one)
        for i,j in pairs:
            b,c,_=colors(x,i,j)
            q=trig(add(sc(R(1)/4,sub(rn[x,j],rn[x,i])),sc(a/R(2).sqrt(),sub(c,b))))
            Y[x,i,j]=q;Y[x,j,i]=inv(q)
            put(off(x,i),j,d(x,j),one)
            put(off(x,j),i,d(x,i),inv(q))
    # Tangent edges with two distinct outward shifts, followed by straight continuation.
    for x in E:
        for i,j in pairs:
            for k in I:
                if k in (i,j) or x[k]:continue
                y=flip(x,k)
                Z=unit(add(L[x,k,i],mul(mul(Y[x,i,j],L[x,k,j]),inv(Y[y,i,j]))))
                put(off(off(x,i),j),k,1,Z)
    for x in E:
        for i,k in permutations(I,2):
            if x[k]:continue
            b=add(rt[x,k,i],*(face(off(x,i),k,j,1,d(x,j))[1:]for j in I if j not in (k,i)))
            Z=mul(trig(b),X[x,k,i])
            put(off(off(x,i),i),k,1,Z)
    return U,X,rn,rt,L,Y

def dist(x):return sum(max(-i,i-1)for i in x)
def audit(U,show=True,cap_sine=".296"):
    V={x for x,y in U}
    def face(x,i,j,t,h):
        y=nxt(x,i,t);v=nxt(x,j,h);u=nxt(y,j,h)
        return mul(mul(U[x,y],U[y,u]),inv(mul(U[x,v],U[v,u])))
    score=R(0);energy=R(0);N=0;K=0;full=0;cap=R(1)
    for x in V:
        for i in I:
            y=nxt(x,i)
            if (x,y) not in U:continue
            if max(dist(x),dist(y))<=1:
                v=add(*(face(x,i,j,1,h)[1:]for j in I for h in (-1,1) if i!=j))
                zcheck(v);K+=1
        for i,j in pairs:
            pts=(x,nxt(x,i),nxt(x,j),nxt(nxt(x,i),j))
            if any(y not in V for y in pts):continue
            p=face(x,i,j,1,1)
            if float(p[0])<=float(cap):cap=p[0]
            assert p[0]>0 and sq(p[1:])<R(cap_sine)**2
            energy+=1-p[0];full+=1
            if min(map(dist,pts))<2:
                score+=1-p[0]
                N+=1
    assert (K,N,full)==(192,552,624)
    if show:print('links, incident, all',K,N,full,'action',score,energy,'peak',(1-cap*cap).sqrt())
    return score,energy
if __name__=='__main__':
    a=links()
    audit(a[0])
