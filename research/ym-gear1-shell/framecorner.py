"""Rational sign realization of the harmonic Hessian and the half step."""
from harmframe import inv,mul,scale,dot,sq,need,add,Random,Q,product,sub
from itertools import combinations
def test(L=(3,2,2,2)):
    I=range(4);signs=list(product((-1,1),repeat=4))
    X=list(product(*(range(n)for n in L)));rng=Random(214)
    def move(x,i,s):
        return x[:i]+((x[i]+s)%L[i],)+x[i+1:]
    U={}
    for x in X:
        for i in I:
            v=tuple(rng.randint(-4,4)for j in range(3));w=sq(v)
            u=scale(Q(1,4+w),(4-w,*scale(4,v)))
            U[x,i,1]=u;U[move(x,i,1),i,-1]=inv(u)
    psi={x:tuple(rng.randint(-2,2)for j in I)for x in X}
    A={(x,i,s):sub(mul(u,psi[move(x,i,s)]),psi[x])for (x,i,s),u in U.items()}
    def G(x,i,s,j,t):
        return sub(mul(U[x,i,s],A[move(x,i,s),j,t]),A[x,j,t])
    D=sum(sq(G(x,i,s,j,t))for x,i,s,j,t in product(X,I,(-1,1),I,(-1,1)))/4
    B=sum(sq(sub(G(x,i,s,j,t),G(x,j,t,i,s)))for x,i,s,j,t in product(X,I,(-1,1),I,(-1,1)))/8
    H={};W={};B1=0;D1=0
    def V(x,s,j):return scale(s[j],A[x,j,s[j]])
    def nbr(x,s,i,forward=True):
        return (move(x,i,s[i])if (s[i]==1)==forward else x,s[:i]+(-s[i],)+s[i+1:])
    for x,s in product(X,signs):
        H[x,s]=sum(sq(V(x,s,j))for j in I)
        E={}
        for i,j in product(I,repeat=2):
            y=move(x,i,s[i]);f=s[:i]+(-s[i],)+s[i+1:]
            c=scale(s[i],sub(mul(U[x,i,s[i]],V(y,f,j)),V(x,f,j)))
            b=add(A[x,i,1],A[x,i,-1]) if i==j else scale(s[i]*s[j],G(x,i,s[i],j,s[j]))
            need(b==c)
            E[i,j]=c;D1+=sq(c)
        need(add(*(E[i,i]for i in I))==add(*(A[x,i,a]for i in I for a in(-1,1))))
        for i,j in combinations(I,2):B1+=sq(sub(E[i,j],E[j,i]))
        for i in I:
            r=sum(dot(V(x,s,j),E[i,j])for j in I)
            w=s[i]*(r-2*dot(V(x,s,i),E[i,i]))
            W[(x,s),i]=(r+w,r-w)
    need((D1,B1)==(16*D,16*B))
    for x,s,i in product(X,signs,I):
        y=nbr(x,s,i)
        need(2*(H[y]-H[x,s])==W[(x,s),i][0]+W[y,i][1])
    print("corner gradients in four dimensions",len(H))
if __name__=="__main__":test()
