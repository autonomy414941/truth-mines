"""Full-amplitude endpoint currents and lifted scalar costs. Exact SU(2) checks."""
from jacobiedge import data,sub,axes
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul,flip,face,product,permutations
from itertools import combinations
def torus(L=(3,2,2,2),seed=414):
    I=range(4);rng=Random(seed)
    X=list(product(*(range(t)for t in L)))
    signs=list(product((-1,1),repeat=4))
    def go(x,i,m):return x[:i]+((x[i]+m)%L[i],)+x[i+1:]
    def vertex(c,s):return tuple((x+(1-y)//2)%t for x,y,t in zip(c,s,L))
    def sample():
        v=tuple(rng.randint(-2,2)for j in range(3));k=sq(v)
        d=rng.choice([80,160,320])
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
    new={};sal=0
    for x in X:
        for i in I:
            def corr(z):
                a=0
                for j in I:
                    if i==j:continue
                    m=scale(z[1][i],sub(EE[z,i,j],scale(Q(1,2),GG[z,i,j])))
                    def real(w):return face(E[w[0]],w[1],i,j)[0]
                    c=real(z);d=real(F(z,i))
                    need(c>0 and d>0)
                    p=dot(m,GG[z,i,j])
                    need(z[1][i]*p*2/(c+d)==d-c)
                    a+=(2/(c+d)-1)*p
                return a
            shift=mean(x,corr)
            sal+=abs(shift)
            for r in (-1,1):
                new[x,i,r]=A[x,i,r]-mean(x,lambda z:si[z][i])/2+r*shift
    need(sal>0)
    for x in X:
        for i in I:
            y=go(x,i,1)
            need(new[x,i,1]-new[y,i,-1]==H0[y]-H0[x])
    print("corrected site flux",L,seed,4*len(X),"edges")
if __name__=="__main__":
    torus()
