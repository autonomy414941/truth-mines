"""Full directional residuals of the exterior defect on rational SU(2) links."""
from sharpforce import Q,Random,need,add,scale,dot,sq,inv,mul,rot,flip,product,permutations
from itertools import combinations
def chi(s,c):
    a=1
    for t in c:a*=s[t]
    return a
def sub(a,b):return add(a,scale(-1,b))
def test(L,seed,d):
    I=range(4);rng=Random(seed)
    X=list(product(*(range(t)for t in L)))
    signs=list(product((-1,1),repeat=4))
    def step(x,i,s):return x[:i]+((x[i]+s)%L[i],)+x[i+1:]
    def sample():
        v=tuple(rng.randint(-3,3)for j in range(3));k=sq(v)
        return scale(Q(1,d*d+k),(d*d-k,*scale(2*d,v)))
    U={(x,i):sample()for x in X for i in I}
    def link(x,i,s):return U[x,i]if s==1 else inv(U[step(x,i,-1),i])
    def path(x,s,i,j):return mul(link(x,i,s[i]),link(step(x,i,s[i]),j,s[j]))
    V={};F={};M={};P=list(combinations(I,2));R=list(combinations(I,3))
    for x,s in product(X,signs):
        for i,j in P:
            z=mul(path(x,s,i,j),inv(path(x,s,j,i)))
            V[x,s,i,j]=scale(s[i]*s[j],z[1:])
            V[x,s,j,i]=scale(-1,V[x,s,i,j])
    def S(A,x,s,i,*t):
        return rot(link(x,i,s[i]),A[step(x,i,s[i]),flip(s,i),*t])
    def g(x,s,i,j):return scale(s[i],sub(V[x,s,i,j],V[x,flip(s,i),i,j]))
    def Lap(x,s,i,j):
        return add(*(sub(V[x,s,i,j],rot(link(x,k,a),V[step(x,k,a),s,i,j]))for k in I for a in [-1,1]))
    def mean(x,h):return sum(h(x,s)for s in signs)/16
    B={};C={};D={};H={};J={};W={};gg={};b={};K={}
    for x,s in product(X,signs):
        for i in I:
            F[x,s,i]=add(*(g(x,s,k,i)for k in I if k!=i))
            gg[x,s,i]=sum(sq(g(x,s,i,j))for j in I if i!=j)
        for i,j,k in R:
            cyc=[(i,j,k),(j,k,i),(k,i,j)]
            z=add(*(scale(s[r],sub(S(V,x,s,r,t,u),V[x,s,t,u])) for r,t,u in cyc))
            for r,t,u in cyc:
                b[x,s,r,t,u]=z;b[x,s,r,u,t]=scale(-1,z)
            W[x,s,i,j,k]=add(*(scale(s[r],V[x,s,t,u]) for r,t,u in cyc))
        for i,j in P:M[x,s,i,j]=Lap(x,s,i,j)
    for x in X:
        H[x]=mean(x,lambda x,s:sum(sq(V[x,s,i,j])for i,j in P))
        J[x]=mean(x,lambda x,s:sum(gg[x,s,i]for i in I))
        K[x]=mean(x,lambda x,s:sum(sq(F[x,s,i])for i in I))
        B[x]=mean(x,lambda x,s:sum(sq(b[x,s,*t])for t in R))
        C[x]=mean(x,lambda x,s:sum(dot(M[x,s,*t],V[x,s,*t])for t in P))
        D[x]=mean(x,lambda x,s:sum(sq(sub(S(V,x,s,i,j,k),V[x,s,j,k])) for i,j,k in permutations(I,3)))/2
        need(mean(x,lambda x,s:sum(sq(W[x,s,*t])for t in R))==2*H[x]+(J[x]-K[x])/4)
        score=0;ang=0;M0={}
        for s in signs:
            for i,j in P:
                T=add(*(scale(-s[k],add(b[x,s,k,i,j],scale(-1,b[x,flip(s,k),k,i,j])))for k in I if k not in (i,j)))
                FF=add(scale(-s[i],sub(S(F,x,s,i,j),F[x,s,j])),scale(s[j],sub(S(F,x,s,j,i),F[x,s,i])))
                need(M[x,s,i,j]==add(T,FF))
                M0[s,i,j]=T
                score+=sq(T)/16
                ang+=dot(V[x,s,i,j],T)/16
        Hk=[Q(0)]*3
        moments={}
        for i,j in P:
            for c in ((),(i,),(j,),(i,j)):
                vv=scale(Q(1,16),add(*(scale(chi(s,c),M0[s,i,j])for s in signs)))
                Hk[len(c)]+=sq(vv)
                moments[i,j,c]=vv
        need(sum(Hk)==score)
        full=lambda s,i,j:add(*(scale(chi(s,c),moments[i,j,c])for c in [(),(i,),(j,),(i,j)])) if i<j else scale(-1,full(s,j,i))
        def proj(s,i,j):
            return add(*(scale(Q(chi(s,c),len(c)+2),moments[i,j,c]) for c in [(),(i,),(j,),(i,j)])) if i<j else scale(-1,proj(s,j,i))
        rem=0
        for s in signs:
            for j in I:
                need(sq(add(*(scale(s[i],sub(full(s,i,j),full(flip(s,i),i,j)))for i in I if i!=j)))==0)
            for i,j,k in R:
                Z=add(*(scale(s[t],proj(s,r,h))for t,r,h in [(i,j,k),(j,k,i),(k,i,j)]))
                rem+=sq(add(b[x,s,i,j,k],scale(Q(1,2),Z)))/16
        need(4*(B[x]-rem)==sum(t/(2+k)for k,t in enumerate(Hk)))
        need(score<=16*B[x] and ang**2<=(8*H[x]+J[x]-K[x])*B[x])
        need(ang==-2*mean(x,lambda x,s:sum(dot(W[x,s,*t],b[x,s,*t])for t in R)))
    for x in X:
        lap=sum(H[x]-H[step(x,i,a)]for i in I for a in [-1,1])
        move=sum(mean(step(x,i,a),lambda y,s:gg[y,s,i])for i in I for a in [-1,1])
        need(C[x]==lap/2+D[x]+J[x]/2+move/4)
    need(sum(K.values())>0)
    print("verified",len(X)*len(signs)*len(P),"directional identities at",L,"seed",seed)
if __name__=="__main__":
    test((3,2,2,2),136,3)
    test((2,2,2,3),55,66)
