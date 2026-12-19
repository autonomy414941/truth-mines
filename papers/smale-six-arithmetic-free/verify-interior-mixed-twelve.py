"""Exact F_1009 replays of the two-group mixed-twelve exclusions.

Requires SymPy; arithmetic takes place in finite-field polynomial rings.
"""
from itertools import product
from sympy import GF
from sympy.polys.rings import ring
P=1009
R,h,t=ring('h,t',GF(P))
p=h
S=R.drop(h)
inv=lambda x:pow(int(x)%P,-1,P)
pat=[s for s in product((-1,0,1),repeat=3) if 1 in s and -1 in s]
def two_shared(u,v,m):
    m=m[:]
    ss=tuple(u+v)
    def tot(k,s): return sum(m[i] for i in range(k,k+3) if ss[i]==s)%P
    mp,nm,mp2,nm2=tot(0,1),tot(0,-1),tot(3,1),tot(3,-1)
    k=u.index(1); m[k]=(m[k]-mp+nm*nm2*inv(mp2))%P
    assert all(m)
    N=[ss[i]*m[i]*inv(tot(i//3*3,ss[i]))*h if ss[i] else R.zero for i in range(6)]
    T=sum(m[:3])%P; U=sum(m[3:])%P; V=-T*inv(U)%P
    z=[R.one,t,-(m[0]+m[1]*t)*inv(m[2]),R.one,t,-(m[3]+m[4]*t)*inv(m[5])]
    D=[N[i]-m[i]*z[i]*(1 if i<3 else V)*inv(2) for i in range(6)]
    force=[]; cubes=[]
    for k,w in [(0,1),(3,V)]:
      dz1=z[k+2]-z[k]; dz2=z[k+2]-z[k+1]
      force.append(-D[k+1]*dz2-D[k]*dz1-m[k+2]*w*dz1*dz2)
      A=[D[k+i]**3*(z[k+j]-z[k+l])*inv((m[k+j]*m[k+l])**2) for i,j,l in [(0,1,2),(1,2,0),(2,0,1)]]
      cubes.extend([A[0]-A[1],A[0]-A[2]])
    ff=force[0].resultant(force[1])
    def form(f,c):
       A=R.zero; B=R.zero
       for (i,j),v in f.items():
        if i:A+=v*t**j
        else:B+=v*t**j
       tot=R.zero
       for (i,j),v in c.items(): tot+=v*t**j*(-B)**i*A**(3-i)
       return tot.drop(h)
    cand=[form(f,c) for f in force for c in cubes]
    col=None
    for i in [0,1]:
     if u[i]!=u[2] or u[1-i]!=-u[i]:continue
     for j in [0,1]:
      if v[j]!=v[2] or v[1-j]!=-v[j]:continue
      if u[i]*(-1 if i==1 else 1)==v[j]*(-1 if j==1 else 1):continue
      col=(z[2]-z[i]).drop(h).monic()
    if col is not None:
     assert ff.rem(col)==S.zero
     cand=[c.exquo(col**3) for c in cand]
    expected=2 if u[1]==u[2] and u[0]==-u[1] and v[1]==v[2] and v[0]==-v[1] else 3
    assert ff.degree()==expected
    gg=ff
    for c in cand: gg=gg.gcd(c)
    assert gg.degree() == 0
    return ff.degree()

patterns=[s for s in product((-1,0,1),repeat=4) if 1 in s and -1 in s]
def connected(signs,m):
 a,b,c,d=m; T=sum(m)%P
 Lp=sum(mi for mi,s in zip(m,signs) if s==1)%P
 Lm=sum(mi for mi,s in zip(m,signs) if s==-1)%P
 r=Lp*inv(Lm)%P; L=T*inv(Lp+Lm)%P
 z=[R.one,-r*R.one,t,-(a-r*b+c*t)*inv(d)]
 N=[mi*({1:L,0:0,-1:-r*L}[s])*inv(2)%P for mi,s in zip(m,signs)]
 f=[a-T*r*inv(1+r),b-T*inv(1+r),c,d]
 D=[n-mi*zi*inv(2) for n,mi,zi in zip(N,m,z)]
 conic=sum((D[i]*z[i]-f[i]*z[i]**2 for i in range(4)),R.zero).drop(p)
 v=[z[0]-z[i] for i in [1,2,3]]
 H=v[0]*(v[2]-v[1])
 X=p*H; Y=v[0]*v[1]*(f[0]*v[2]-D[0])-p*v[1]*(v[2]-v[0])
 G=[di*H for di in D]
 E=[(0,1,X),(0,2,Y),(0,3,G[0]-X-Y),(1,2,-G[3]-X-Y),(1,3,G[1]+G[3]+Y),(2,3,G[2]+G[3]+X)]
 F=[R.zero]*4
 for i,j,U in E:
   L=U**3*(z[i]-z[j])*inv((m[i]*m[j])**2); F[i]+=L; F[j]-=L
     # a collapsed primary color class is never an admissible z row.
 assert all(g.degree(p)==3 for g in F)
 if signs[:2]==(1,-1) and signs[2] == -signs[3] and signs[2]:
   conic=conic.exquo((t-(1 if signs[2]>0 else -r)).drop(p))
 GCD=conic
 for i in [1,2,3]: GCD=GCD.gcd(F[0].resultant(F[i]))
 return conic.degree(),GCD.degree(),GCD.monic().as_expr()

def three_shared(ug, vg, original):
    m = original[:]
    def cell(offset, signs, value):
        return sum(m[offset+j] for j in range(3) if signs[j] == value) % P
    index = ug.index(1)
    m[index] = (m[index] - cell(0,ug,1)
                + cell(0,ug,-1)*cell(3,vg,-1)*inv(cell(3,vg,1))) % P
    if not all(m):
        return False
    z = [(m[(j+1)%3]*m[3+(j+2)%3]-m[(j+2)%3]*m[3+(j+1)%3]) % P
         for j in range(3)]
    if not all(z) or len(set(z)) < 3:
        return False
    for shift in [0,3]:
        q = [(m[shift+j]*m[shift+k])**2*inv(z[j]-z[k]) % P
             for j,k in [(0,1),(1,2),(2,0)]]
        if (sum(q)**3-27*q[0]*q[1]*q[2]) % P:
            return True
    return False


def main():
    from collections import Counter
    reduced = Counter()
    exceptions = 0
    mass_samples = [
        [2,3,5,7,11,13],[3,5,11,13,7,19],[17,3,11,31,13,7],[2,5,13,17,19,23],
    ]
    for u in pat:
        for v in pat:
            reduced[two_shared(u,v,mass_samples[0])] += 1
            if tuple(-a for a in u)==v:
                exceptions+=1
                continue
            assert any(three_shared(u,v,m) for m in mass_samples),(u,v)
    assert reduced=={2:4,3:140} and exceptions==12
    print("split ordinary triangles: 144 two-row cases; 132 three-row witnesses and 12 symbolic boundaries")
    rank=0
    for s in patterns:
        if s in [(1,-1,-1,-1),(1,-1,1,1)]:
            continue # equal-color collision, excluded using the moment identity
        a=[connected(s,m) for m in ([2,3,5,7],[17,3,11,31])]
        assert any(q[1]==0 for q in a),s
        rank+=1
    assert rank==48
    print("connected K4: 48 finite-field rank witnesses and 2 symbolic boundaries")


if __name__=="__main__":
    main()
