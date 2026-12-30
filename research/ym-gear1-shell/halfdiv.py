"""Half-mesh point equation at every site and sign. Exact quaternions."""
from jacobiedge import data,sub,axes
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul,flip,face,product,permutations
from itertools import combinations
def torus(L=(3,2,2,2),seed=393):
    I=range(4);rng=Random(seed)
    X=list(product(*(range(t)for t in L)))
    signs=list(product((-1,1),repeat=4))
    def go(x,i,m):return x[:i]+((x[i]+m)%L[i],)+x[i+1:]
    def vertex(c,s):return tuple((x+(1-y)//2)%t for x,y,t in zip(c,s,L))
    def sample():
        v=tuple(rng.randint(-2,2)for j in range(3));k=sq(v)
        d=rng.choice([1,2,4,7] if seed==393 else [80,160,320])
        return scale(Q(1,d*d+k),(d*d-k,*scale(2*d,v)))
    U={(x,i):sample()for x in X for i in I}
    E={}
    for c in X:
        E[c]={}
        for s in signs:
            x=vertex(c,s)
            for i in I:
                E[c][s,i]=U[x,i]if s[i]>0 else inv(U[go(x,i,-1),i])
    Hmix={};D0={};W={};K={};rhs={};H={};sa={};si={}
    T=list(combinations(I,3))
    for c,s in product(X,signs):
        z=(c,s)
        J=[0]*4;M=0;W[z]={}
        Rr=[0]*4;Ff=[0]*4
        for j in I:
            Y={}; Hmix[z,j]=0
            for i in I:
                if i==j:continue
                v=face(E[c],s,i,j)
                w=face(E[go(c,i,-s[i])],flip(s,i),i,j)
                Ff[i]+=sq(add(v[1:],w[1:]))
                W[z][i,j]=scale(s[j],v[1:])
                Y[i]=scale(s[j],add(v[1:],w[1:]))
                J[i]+=s[i]*dot(W[z][i,j],Y[i])
                M+=sq(Y[i])
            force=add(*Y.values())
            for i in Y:
                W[z][i,j]=dot(W[z][i,j],force)
        for t in T:
            f,y,A,R,B,tau=data(E[c],t,s)
            for i in t:
                J[i]+=s[i]*dot(A[i],B[i])
                Rr[i]+=sq(B[i])
                M+=sq(B[i])
            H[c,s,t]=(y,tau)
        for i in I:
            Hmix[z,i]=sum(sq(face(E[c],s,j,k)[1:]) if i in(j,k) else 2*(1-face(E[c],s,j,k)[0]) for j,k in combinations(I,2))
        D0[z]=M;K[z]=J
        sa[z]=Rr;si[z]=Ff
    def S(z,i):return z[0],flip(z[1],i)
    def F(z,i):return go(z[0],i,-z[1][i]),flip(z[1],i)
    def yy(z,t,i):return H[z[0],z[1],t][0][i]
    def tt(z,t):return H[z[0],z[1],t][1]
    chi={z:Q(1+rng.randrange(3),3) for z in D0}
    a={(z,i):Q(rng.randint(-7,7),11)for z in D0 for i in I}
    psi={z:Q(1+rng.randrange(11),3)for z in D0}
    def step(z,i,d):return (S if d==z[1][i] else F)(z,i)
    def g(z,i,d):return (sa if d==z[1][i] else si)[z][i]
    total=0;test=0;split=0
    for z in D0:
        C=0;ff=0;div=0;op=0
        for t in T:
            for i,j,k in permutations(t):
                for w in (z,F(z,i)):
                    C+=yy(w,t,i)*(yy(w,t,j)+yy(S(w,j),t,j))-tt(S(w,k),t)
        for i,j in permutations(I,2):
            ff+=W[z][i,j]+W[S(z,i)][i,j]
        for i in I:
            div+=z[1][i]*(K[S(z,i)][i]-K[F(z,i)][i])
        need(C+ff==D0[z]-div)
        total+=psi[z]*(C+ff)
        test+=psi[z]*D0[z]
        split+=chi[z]*D0[z]
        for i in I:
            p=step(z,i,1);q=step(z,i,-1)
            need(g(z,i,1)==g(p,i,-1))
            need(2*K[z][i]==Hmix[p,i]-Hmix[q,i]-g(z,i,1)+g(z,i,-1))
            dp=psi[p]-psi[q]
            test+=dp*K[z][i]
            split+=(dp-a[z,i])*K[z][i]-(a[p,i]-a[q,i])*Hmix[z,i]/2
            split+=(psi[z]+psi[p]-chi[z]-chi[p]+(a[p,i]-a[z,i])/2)*g(z,i,1)
            op+=2*Hmix[z,i]-Hmix[step(p,i,1),i]-Hmix[step(q,i,-1),i]
            op+=g(z,i,1)+g(z,i,-1)+g(p,i,1)+g(q,i,-1)
        need(op==2*(C+ff))
        rhs[z]=C
    need(total==test==split)
    need(len(set(rhs.values()))>1)
    print("pointwise half-mesh equation",L,seed,len(rhs))
if __name__=="__main__":
    torus()
    torus((2,2,3,2),534)
