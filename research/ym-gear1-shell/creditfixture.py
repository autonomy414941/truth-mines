"""Rational checks of edge transport, cancellation, and the refinement symbol."""
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul,rot,product
from itertools import combinations
from math import comb
def torus(L,seed,den):
    I=range(4);rng=Random(seed)
    X=list(product(*(range(t)for t in L)))
    def go(x,i,s):return x[:i]+((x[i]+s)%L[i],)+x[i+1:]
    def sample():
        v=tuple(rng.randint(-2,2)for j in range(3));k=sq(v)
        d=den*rng.choice([1,2])
        return scale(Q(1,d*d+k),(d*d-k,*scale(2*d,v)))
    U={(x,i):sample()for x in X for i in I}
    def E(x,i,s):return U[x,i]if s>0 else inv(U[go(x,i,-1),i])
    def P(x,i,s,j,t):
        a=mul(E(x,i,s),E(go(x,i,s),j,t))
        b=mul(E(x,j,t),E(go(x,j,t),i,s))
        return mul(a,inv(b))
    H={};J={};W={};amp={}
    for x in X:
        H[x]=0;amp[x]=0
        for i,j in combinations(I,2):
            for s,t in product([-1,1],repeat=2):
                r=P(x,i,s,j,t)
                need(sq(r)==1)
                if den>=400:need(2-2*r[0]<=Q('.082')**2)
                H[x]+=(1-r[0])/2;amp[x]+=sq(r[1:])/4
        for i,s in product(I,[-1,1]):
            for j in I:
                if i==j:continue
                a,b=[scale(s*t,P(x,i,s,j,t)[1:]) for t in [1,-1]]
                J[x,i,s,j]=scale(Q(1,2),add(a,b))
                W[x,i,s,j]=scale(Q(1,2),add(a,scale(-1,b)))
    def values(x,i,s):
        y=go(x,i,s);a=H[x]+H[y]
        u=(H[y]-H[x])/a if a else 0
        f=sum(sq(J[x,i,s,j])for j in I if i!=j)
        w=sum(sq(W[x,i,s,j])for j in I if i!=j)
        need(H[y]>=(f+w)/2)
        if den>=400:need((1+u)*amp[x]>=Q('.998')*(1-u)*(f+w)/2)
        return u,f,w
    total=0
    for x,i in product(X,I):
        y=go(x,i,1)
        for j in I:
            if i!=j:
                for Z in [J,W]:need(Z[x,i,1,j]==rot(E(x,i,1),Z[y,i,-1,j]))
        s,f,w=values(x,i,1)
        t,g,v=values(y,i,-1)
        need(t==-s and f==g and v==w)
        total+=s**3*(1699815939*f+2453234709*w)+t**3*(1699815939*g+2453234709*v)
    need(total==0)
    print("edges",4*len(X),"capped",den>=400)
def masks():
    for n in [1,2,3,4,7,19,27]:
        h=[Q(((103*i+13)**7%151),157)for i in range(n)]
        y=[0]*(2*n)
        for i,a in enumerate(h):
            for k in range(9):y[(2*i+k)%(2*n)]+=a*comb(8,k)/128
        q0=sq(h)-sq(y)/2
        d=lambda a:[x-a[i-1]for i,x in enumerate(a)]
        a=h;z=0
        for k,c in enumerate([8,-20,16,-2],1):
            a=d(a);z+=c*sq(a)/16**k
        need(q0==z)
    need(sum(sum(4*Q(comb(k,i)*comb(k,i+1),2**k*comb(k+1,i+1))for i in range(k)) for k in range(1,6))==Q('7.1'))
    print('refinement symbol checked on seven cycles')
if __name__=='__main__':
    torus((3,3,3,3),862,406)
    torus((2,2,2,2),84,3)
    masks()
