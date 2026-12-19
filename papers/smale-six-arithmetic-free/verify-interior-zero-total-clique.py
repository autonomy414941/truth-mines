"""Exact rational and Gaussian-rational T=0 clique obstructions."""
from itertools import permutations
from sympy import QQ, QQ_I, I
from sympy.polys.rings import ring
def witness(K,m,z):
 R,p,r=ring('p,r',K)
 a,b,c,d=m
 n=[mi*(zi-r)/2 for mi,zi in zip(m,z)]
 v=[z[0]-zi for zi in z[1:]]
 H=v[0]*(v[2]-v[1])
 X=p*H; Y=v[0]*v[1]*(-a*v[2]-n[0])-p*v[1]*(v[2]-v[0])
 G=[q*H for q in n]
 U=[X,Y,G[0]-X-Y,-G[3]-X-Y,G[1]+G[3]+Y,G[2]+G[3]+X]
 F=[R.zero]*4
 for (i,j),u in zip(((0,1),(0,2),(0,3),(1,2),(1,3),(2,3)),U):
  L=u**3*(z[i]-z[j])/((m[i]*m[j])**2)
  F[i]+=L;F[j]-=L
 Rs=[F[0].resultant(f) for f in F[1:]]
 g=Rs[0].gcd(Rs[1]).gcd(Rs[2])
 return [f.degree() for f in Rs],g.monic()
def check(K,base,rows):
    rat=lambda a,b:K.convert(a)/K.convert(b)
    rows=list(map(K.convert,rows))
    count=0
    for perm in permutations(range(4)):
        m=[base[i] for i in perm]
        u=[rat(rows[i]-rows[perm[0]],rows[perm[1]]-rows[perm[0]]) for i in perm]
        a,b,c,d=m
        alt=-rat(2*b,c+d)-u[2]
        assert alt!=u[2]
        for branch,z3 in enumerate((u[2],alt)):
            z=[K.zero,K.one,z3,-(b+c*z3)/d]
            assert all(sum(mi*zi**k for mi,zi in zip(m,z))==K.zero for k in range(3))
            assert len(set(z))==4
            assert any(sum(mj*(zi-zj)**7 for mj,zj in zip(m,z))!=K.zero for zi in z)
            deg,g=witness(K,m,z)
            assert deg==[9,9,9] and g.degree()==0,(perm,branch,deg,g)
            count+=1
    assert count==48
    print(f"{K}: 48 shape/role witnesses, divergent kernel excluded and degree-nine gcd one")


if __name__=="__main__":
    check(QQ,[-3,8,-6,1],[0,1,2,4])
    check(QQ_I,[2,-8,3,3],[0,1,(4+2*I)/3,(4-2*I)/3])
