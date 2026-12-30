"""Full-site Kato after projection of edge sign dependence. Exact SU(2) checks."""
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
    EH={};EE={};GG={};AA={};pow2={};torque={}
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
            for i in Y:
                EE[z,i,j]=W[z][i,j];GG[z,i,j]=Y[i]
            force=add(*Y.values())
            for i in Y:
                W[z][i,j]=dot(W[z][i,j],force)
        for t in T:
            f,y,A,R,B,tau=data(E[c],t,s)
            for i in t:
                AA[z,i,t]=A[i]
                J[i]+=s[i]*dot(A[i],B[i])
                Rr[i]+=sq(B[i])
                M+=sq(B[i])
            H[c,s,t]=(y,tau)
        for i in I:
            Hmix[z,i]=sum(sq(face(E[c],s,j,k)[1:]) if i in(j,k) else 2*(1-face(E[c],s,j,k)[0]) for j,k in combinations(I,2))
        EH[z]=sum(2*(1-face(E[c],s,i,j)[0]) for i,j in combinations(I,2))
        D0[z]=M;K[z]=J
        sa[z]=Rr;si[z]=Ff
    def S(z,i):return z[0],flip(z[1],i)
    def F(z,i):return go(z[0],i,-z[1][i]),flip(z[1],i)
    def yy(z,t,i):return H[z[0],z[1],t][0][i]
    def tt(z,t):return H[z[0],z[1],t][1]
    at={(vertex(c,s),s):(c,s) for c,s in D0}
    def mean(x,f):
        return sum(f(at[x,s])for s in signs)/16
    A={};B={};H0={};CD={}
    for x in X:
        for i in I:
            B[x,i]=mean(x,lambda z:Hmix[z,i]-si[z][i]/2)
            for a in [-1,1]:
                A[x,i,a]=mean(x,lambda z:(a+z[1][i])*K[z][i])
        H0[x]=mean(x,lambda z:EH[z])
    for x in X:
        def charge(z):
            c=0
            for t in T:
                for i,j,k in permutations(t):
                    for w in (z,F(z,i)):
                        c+=yy(w,t,i)*(yy(w,t,j)+yy(S(w,j),t,j))-tt(S(w,k),t)
            return c+sum(W[z][i,j]+W[S(z,i)][i,j]for i,j in permutations(I,2))
        cc=mean(x,charge)
        lap=0
        for i in I:
            for a in [-1,1]:
                y=go(x,i,a)
                need(A[x,i,a]-A[y,i,-a]==B[y,i]-B[x,i])
                lap+=B[x,i]-B[y,i]
        need(cc==mean(x,D0.get)+lap/2)
        U={(i,a):Q(rng.randint(-9,9),11)for i in I for a in [-1,1]}
        # Check the full symmetric matrix on a random signed argument.
        h={i:(U[i,1]+U[i,-1])/2 for i in I}
        d={i:(U[i,1]-U[i,-1])/2 for i in I}
        V={i:h[i]**2+d[i]**2 for i in I}
        lhs=rhs=res=0
        for s in signs:
            z=at[x,s];v=[U[i,s[i]]for i in I]
            for j in I:
                Lc=[]
                for i in I:
                    if i==j:continue
                    g=scale(Q(1,2),GG[z,i,j])
                    M=scale(s[i],sub(EE[z,i,j],g))
                    P=add(scale(d[i],M),scale(h[i],g))
                    need(P==scale(Q(1,2),add(scale(v[i],EE[z,i,j]),
                                    scale(U[i,-s[i]],EE[F(z,i),i,j]))))
                    Lc.append(P)
                    res+=sq(sub(scale(h[i],M),scale(d[i],g)))
                lhs+=sum(map(sq,Lc))-sq(add(*Lc))/3
            for t in T:
                Lc=[scale(v[i],AA[z,i,t]) for i in t]
                lhs+=sum(map(sq,Lc))-sq(add(*Lc))/3
                for i,j,k in axes(t):
                    rhs-=v[i]*v[j]*(tt(S(z,k),t)-yy(z,t,i)*yy(z,t,j))
            res+=sum(V[i]*(EH[z]-Hmix[z,i])for i in I)
            rhs+=sum(V.values())*EH[z]
        need(3*lhs==2*(rhs-res) and res>0)
    print("integer site flux and compressed Gram",L,seed,len(X),"sites")
if __name__=="__main__":
    torus((3,2,3,2),393)
    torus((2,3,2,2),562)
