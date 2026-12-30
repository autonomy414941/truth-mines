"""Rational off-shell tests of the shared norms, shifts and linear cancellation."""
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
    dual=Q(0);un=Q(0);right=Q(0);left=Q(0);A2=Q(0);A1=Q(0)
    weight={x:Q(rng.randrange(1,30),17)for x in X}
    for x,i in product(X,I):
        y=go(x,i,1)
        for j in I:
            if i!=j:
                for Z in [J,W]:need(Z[x,i,1,j]==rot(E(x,i,1),Z[y,i,-1,j]))
        s,f,w=values(x,i,1)
        t,g,v=values(y,i,-1)
        need(t==-s and f==g and v==w)
        total+=weight[x]*(weight[y]/weight[x]-1)*w+weight[y]*(weight[x]/weight[y]-1)*v
    # Direct six-term fourth power sum vs. shared-face regrouping.
    def Y(x,i,s,j,t):return 2-2*P(x,i,s,j,t)[0]
    def d(x,j,i,s):return sum(Y(x,j,t,i,s)for t in [-1,1])/2
    for x in X:
        for i,s in product(I,[-1,1]):
            y=go(x,i,s);A=sum(d(x,j,i,s)for j in I if i!=j)
            need(A==sum(d(y,j,i,-s)for j in I if i!=j))
            A2+=weight[y]**2*A/2
            for k in I:
                if k==i:continue
                for t in [-1,1]:
                    R=sum(d(x,j,k,t)for j in I if j not in (i,k))
                    dual+=Y(x,i,s,k,t)*R*R/4
                    un+=Y(x,i,s,k,t)*R/4
                    A1+=Y(x,i,s,k,t)*weight[y]**2/4
                    right+=Y(x,i,s,k,t)*R*weight[y]/4
                    for j in I:
                        if j in (i,k):continue
                        for r in [-1,1]:
                            left+=weight[x]*Y(x,i,s,k,t)*Y(y,j,r,k,t)/8
    need(A1==A2==2*sum(weight[x]**2*H[x]for x in X))
    need(right==left and right**2<=A1*dual and un<=Q(4,3)*sq(list(H.values())))
    need(dual<=8*un)
    if den>=400:need(dual<=2*Q('.082')**2*un)
    need(total==0)
    print("edges",4*len(X),"capped",den>=400)
if __name__=='__main__':
    torus((3,2,3,2),862,406)
    torus((2,2,2,2),84,3)
