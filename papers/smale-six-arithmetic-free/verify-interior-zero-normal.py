"""Exact replays for undirected residues with vanishing log-mass normal.

SymPy rings use rational or prime-field arithmetic throughout.
"""
from collections import Counter
from itertools import combinations, product
from sympy import GF, Matrix, QQ
from sympy.polys.rings import ring

P=1009
inv=lambda x:pow(int(x)%P,-1,P)

def pure_zero_K5():
    R,t,s=ring('t,s',QQ)
    basis=[(i,j) for i in range(4) for j in range(4)]
    n=0
    for a,b,c,d,e in product((-1,1),repeat=5):
        f=(-t*t+a)*(1-t)**2-b*t*t
        g=(-s*s+c)*(1-s)**2-d*s*s
        h=(c*t*t-a*s*s)*(t-s)**2-e*t*t*s*s
        cols=[]
        for i,j in basis:
            zz=(h*t**i*s**j).div((f,g))[1]
            cols.append([zz.get(ij,0) for ij in basis])
        assert Matrix(cols).det()!=0,(a,b,c,d,e)
        n+=1
    assert n==32
    print("pure zero-normal K5: 32 nonsingular rational quotient matrices")


def sourced_zero_k4(m):
 R,p,t=ring('p,t',GF(P))
 m0,a,b,c=m
 z=[0,R.one,t,-(a+b*t)*inv(c)]
 D=[-mi*zi*inv(2) for mi,zi in zip(m,z)]
 Q=sum((m[i]*z[i]**2 for i in range(1,4)),R.zero).drop(p)
 v=[-z[i] for i in [1,2,3]]; f0=-(a+b+c)
 H=v[0]*(v[2]-v[1])
 X=p*H; Y=v[0]*v[1]*(f0*v[2]-D[0])-p*v[1]*(v[2]-v[0])
 G=[di*H for di in D]
 E=[(0,1,X),(0,2,Y),(0,3,G[0]-X-Y),(1,2,-G[3]-X-Y),(1,3,G[1]+G[3]+Y),(2,3,G[2]+G[3]+X)]
 F=[R.zero]*4
 for i,j,U in E:
   L=U**3*(z[i]-z[j])*inv((m[i]*m[j])**2); F[i]+=L; F[j]-=L
 assert all(x.degree(p)==3 for x in F) and Q.degree()==2
 GCD=Q
 for i in [1,2,3]:GCD=GCD.gcd(F[0].resultant(F[i]))
 return GCD.degree()


def parts(seq,n=4):
 if not seq:
  if n==0: yield ()
  return
 if n<=0:return
 a,*b=seq
 for k in range(len(b)+1):
  for c in combinations(b,k):
   for q in parts(tuple(x for x in b if x not in c),n-1):yield ((a,)+c,)+q
def split_zero(groups,i,base):
 R,t=ring('t',GF(P))
 m=base[:];T=[sum(m[x] for x in g)%P for g in groups]
 oth=set(range(4))-{0,i}; val=1
 for j in oth:val=val*T[j]%P
 val=val*inv(T[i])%P
 j=groups[0][0];m[j]=(m[j]+val-T[0])%P
 if not all(m):return None
 def force(a,b,c):return 3*b*(b+c)*t**2+(6*a*b+2*c*(a+b+c))*t+3*a*(a+c)
 F=force(*m[:3]);G=force(*m[3:]); assert F.degree()==G.degree()==2
 k2=F.gcd(G).degree()
 z=[(m[(j+1)%3]*m[3+(j+2)%3]-m[(j+2)%3]*m[3+(j+1)%3])%P for j in range(3)]
 if len(set(z))!=3 or not all(z):return k2, None
 k3=False
 for k in [0,3]:
  q=[m[k+i]**3*z[i]**3*(z[j]-z[l])*inv((m[k+j]*m[k+l])**2)%P for i,j,l in [(0,1,2),(1,2,0),(2,0,1)]]
  if len(set(q))!=1:k3=True
 return k2,k3


def main():
    pure_zero_K5()
    a,b,c=3,5,7
    for d in (2,b*c*inv(a)%P,a*c*inv(b)%P,a*b*inv(c)%P):
        assert sourced_zero_k4((d,a,b,c))==0
    print("sourced zero-normal K4: 4 finite-field quotient witnesses")
    for triple in combinations(range(4),3):
        for opposite in triple:
            first, second = (i for i in triple if i != opposite)
            m = [7]*4
            m[first],m[second],m[opposite] = [inv(x*x) for x in (2,3,5)]
            assert sourced_zero_k4(m)==0,(triple,opposite)
    print("sourced zero-normal K4: 12 pure-triangle resonance witnesses")
    out=Counter()
    for k in [4,5,6]:
        for sub in combinations(range(6),k):
            for groups in parts(sub):
                for i in [1,2,3]:
                    results=[split_zero(groups,i,z) for z in [
                        [2,3,5,7,11,13],[17,3,11,31,13,7],[2,5,13,17,19,23],
                    ]]
                    b2=any(x is not None and x[0]==0 for x in results)
                    b3=any(x is not None and x[1] is True for x in results)
                    assert b2
                    if not b3:
                        cells=[set(g) for g in groups]
                        left=[j for j,g in enumerate(cells) if g <= {0,1,2}]
                        right=[j for j,g in enumerate(cells) if g <= {3,4,5}]
                        assert len(left)==len(right)==2
                        for j in left:
                            jj=next(k for k in right if cells[k]=={x+3 for x in cells[j]})
                            assert ((j in [0,i]) != (jj in [0,i]))
                    out[b3]+=1
    assert out=={True:414,False:6}
    print("split zero-normal triangles: 420 two-row witnesses, 414 three-row witnesses, 6 symbolic coincident-row patterns")


if __name__=="__main__":
    main()
