"""Harmonic frame identities with both residuals present, by fractions."""
from sharpforce import inv,mul,scale,dot,sq,need,add,Random,Q,product
def sub(a,b):return add(a,scale(-1,b))
one=(1,0,0,0)
def test(L,seed):
    r=Random(seed)
    dirs=range(1,len(L)+1)
    both=list(dirs)+[-i for i in dirs]
    lattice=list(product(*(range(k)for k in L)))
    def nb(x,a):
        i=abs(a)-1
        return x[:i]+((x[i]+(1 if a>0 else -1))%L[i],)+x[i+1:]
    def unit():
        v=tuple(r.randint(-4,4) for i in range(3))
        d=r.randint(1,4)
        return scale(Q(1,d*d+sq(v)),(d*d-sq(v),*scale(2*d,v)))
    U={(x,a):unit()for x in lattice for a in dirs}
    for x in lattice:
        for a in dirs:U[x,-a]=inv(U[nb(x,-a),a])
    psi={x:tuple(r.randint(-3,3)for j in range(4))for x in lattice}
    A={(x,a):sub(mul(U[x,a],psi[nb(x,a)]),psi[x])for x in lattice for a in both}
    lap={x:scale(-1,add(*(A[x,a]for a in both)))for x in lattice}
    def path(x,a,b):return mul(U[x,a],U[nb(x,a),b])
    L2=4*sum(sq(v)for v in lap.values())
    D=C=B=M=Y=F=K=Z=0
    for x in lattice:
        G={(a,b):sub(mul(U[x,a],A[nb(x,a),b]),A[x,b])for a,b in product(both,repeat=2)}
        for b in both:
            J=mul(U[x,b],psi[nb(x,b)])
            S=sub(mul(U[x,b],lap[nb(x,b)]),lap[x])
            H=add(*(sub(A[x,b],mul(U[x,a],A[nb(x,a),b]))for a in both))
            for a in both:
                D+=sq(G[a,b])
                C+=dot(G[a,b],G[b,a])
                B+=sq(sub(G[a,b],G[b,a]))/2
                if abs(a)==abs(b):continue
                P=mul(path(x,a,b),inv(path(x,b,a)))
                y=1-P[0]
                Qf=(0,*P[1:])
                z=mul(U[x,b],A[nb(x,b),a])
                S=sub(S,mul(sub(P,one),add(J,z)))
                M+=dot(A[x,a],mul(sub(P,one),A[x,b]))
                Y+=y*sq(A[x,b])
                F+=2*dot(A[x,b],mul(Qf,J))
                K+=y*sq(psi[x])
                Z+=dot(A[x,a],mul(Qf,A[x,b]))+y*sq(sub(A[x,a],A[x,b]))/2
            need(H==S)
    need(K==B==D-C==M+Y-F==Z-F and D==L2+2*M+Y-F and C==L2+M and F and L2)
    print("torus",L,"directed links",len(A),"ok")
if __name__=="__main__":
    for i,L in enumerate([(3,3,3),(3,3,2,2),(2,3,2,2,2)]):test(L,27+i)
