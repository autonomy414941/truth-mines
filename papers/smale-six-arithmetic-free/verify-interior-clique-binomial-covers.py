"""Degree-preserving F_1009 resultant certificate for two matched K4 covers."""
from functools import lru_cache
from sympy import GF
from sympy.polys.rings import ring
P=1009
R,C=ring('C',GF(P))
inv=lambda x:pow(x%P,-1,P)
edges=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
# Padded resultant in t: Qlead^33*Norm_Q(Res_p(F0,Fj)).
# t degree of each p coefficient is <=7-i; r degree <=13-2*i.
# Each p-Sylvester term has total p-index weight 9, so the
# resultant has total (t,r) degree <=60 and t degree <=33.
# The padded t-Sylvester terms have t-index weight 66, hence
# outer degree in r <=2*60+33*3-66=153.
def at(kind,m,r):
    a,b,c,d=m; T=sum(m)
    W=2*(1+r)
    z=[(1,0),(-r,0),(0,1),((b*r-a)*inv(d),-c*inv(d))]
    f=[a*W-2*T*r,b*W-2*T,c*W,d*W]
    N=[T*r*k for k in ((-3,1,1,1) if kind=='star' else (-1,1,0,0))]
    Q=[0,0,0]
    for i,(x,y) in enumerate(z):
        A=(1+r)*m[i]+f[i]
        Q[0]=(Q[0]+N[i]*x-A*x*x)%P
        Q[1]=(Q[1]+N[i]*y-2*A*x*y)%P
        Q[2]=(Q[2]-A*y*y)%P
    l0,l1=(-Q[0]*inv(Q[2]))%P,(-Q[1]*inv(Q[2]))%P
    zero=(0,0)
    add=lambda a,b:((a[0]+b[0])%P,(a[1]+b[1])%P)
    sub=lambda a,b:((a[0]-b[0])%P,(a[1]-b[1])%P)
    mul=lambda a,b:((a[0]*b[0]+l0*a[1]*b[1])%P,(a[0]*b[1]+a[1]*b[0]+l1*a[1]*b[1])%P)
    sc=lambda a,k:(a[0]*k%P,a[1]*k%P)
    v=[sub(z[0],zi) for zi in z[1:]]
    H=mul(v[0],sub(v[2],v[1]))
    D=[sub((N[i],0),sc(z[i],m[i]*(1+r))) for i in range(4)]
    G=[mul(di,H) for di in D]
    X=(zero,H)
    Y=(mul(mul(v[0],v[1]),sub(sc(v[2],f[0]),D[0])),sc(mul(v[1],sub(v[2],v[0])),-1))
    U=[X,Y, (sub(sub(G[0],X[0]),Y[0]),sc(add(X[1],Y[1]),-1)),
       (sub(sub(sc(G[3],-1),X[0]),Y[0]),sc(add(X[1],Y[1]),-1)),
       (add(add(G[1],G[3]),Y[0]),Y[1]),(add(add(G[2],G[3]),X[0]),X[1])]
    F=[[zero]*4 for _ in range(4)]
    for (i,j),(u,vv) in zip(edges,U):
        edge=sc(sub(z[i],z[j]),inv(m[i]**2*m[j]**2))
        vals=[mul(mul(u,u),u),sc(mul(mul(u,u),vv),3),sc(mul(mul(u,vv),vv),3),mul(mul(vv,vv),vv)]
        for k,Fk in enumerate(vals):
            val=mul(Fk,edge)
            F[i][k]=add(F[i][k],val);F[j][k]=sub(F[j][k],val)
    def result(g,h):
        matrix=[[zero]*6 for _ in range(6)]
        for row in range(3):
            matrix[row][row:row+4]=g[::-1]
            matrix[row+3][row:row+4]=h[::-1]
        @lru_cache(None)
        def det(mask):
            if not mask:return (1,0)
            out=zero;r=6-mask.bit_count()
            k=0
            for j in range(6):
                if (mask>>j)&1:
                    if matrix[r][j]!=zero:
                        v=mul(matrix[r][j],det(mask^(1<<j)))
                        out=add(out,v) if k%2==0 else sub(out,v)
                    k+=1
            return out
        return det(63)
    Rs=[result(F[0],f) for f in F[1:]]
    Rs+= [add(Rs[0],Rs[1]),add(Rs[0],Rs[2]),add(Rs[1],Rs[2])]
    # Norm(a+b t)=(a+b t_1)*(a+b t_2)
    return [pow(Q[2],33,P)*(a*a+l1*a*b-l0*b*b)%P for a,b in Rs]

def witness(kind,m):
    factor=(m[1]*m[2]*m[3]*inv(m[0]**3) if kind=='star' else m[1]*inv(m[0]))%P
    pol=[R.zero]*6
    prod=R.one
    for cc in (cc for cc in range(P) if (1+cc*factor)%P):
        Y=at(kind,m,cc*factor%P)
        mult=inv(int(prod.evaluate(C,cc)))
        for i,y in enumerate(Y):
            pol[i]+=prod*((y-int(pol[i].evaluate(C,cc)))*mult%P)
        prod*=C-cc
        if prod.degree()==154:break
    for cc in (303,355,500):
        if (1+cc*factor)%P:
            assert at(kind,m,cc*factor%P)==[int(p.evaluate(C,cc))%P for p in pol]
    assert all(p.degree()==153 for p in pol)
    G=pol[0]
    for p in pol[1:]:G=G.gcd(p)
    print(kind,m,G.degree(),[p.degree() for p in pol],flush=True)
    return G
def main():
    for kind in ("star", "paired"):
        G=R.zero
        for m in ((2,3,5,7),(3,4,2,5)):
            G=G.gcd(witness(kind,m))
        assert G.degree()==0
        print(kind, "joint gcd degree 0",flush=True)


if __name__ == "__main__":
    main()
