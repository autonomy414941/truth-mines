"""Exact partner witnesses on the sourced opposite-pair triangle surface."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

from sympy import GF
from sympy.polys.rings import ring

HERE=Path(__file__).parent
K4=run_path(str(HERE/'verify-interior-k4-sourced-partners.py'))
PATHS=run_path(str(HERE/'verify-interior-k4-multiple-partners.py'))
ZERO=run_path(str(HERE/'verify-interior-zero-normal.py'))['sourced_zero_k4']
P=1009
inv=lambda x:pow(int(x)%P,-1,P)


def sourced(base,T,origin,seed):
    a,b=(x*x%P for x in seed)
    x,y=[i for i in T if i!=origin]
    m=base[:]
    n=[0]*len(m)
    m[x],m[y],m[origin]=a,b,(seed[0]*seed[1])**3*inv((a+b)**2)%P
    n[x]=(3*b-a)*inv(2*(a+b))%P
    n[y]=(3*a-b)*inv(2*(a+b))%P
    n[origin]=P-1
    return m,n


def split_six_aux(P,m,xs):
 inv=lambda x:pow(int(x)%P,-1,P)
 R,p,t=ring('p,t',GF(P))
 a,b,c,d,e,f=m
 W=1;V=-(a+b+c)*inv(d+e+f)%P
 z=[R.one,t,-(a+b*t)*inv(c),R.one,t,-(d+e*t)*inv(f)]
 N=[xs[i]*p if i<3 else 0 for i in range(6)]
 D=[N[i]-m[i]*z[i]*(1 if i<3 else V)*inv(2) for i in range(6)]
 forces=[];cubes=[]
 for k,W0 in [(0,1),(3,V)]:
  A,B=z[k+2]-z[k],z[k+2]-z[k+1]
  forces.append(-D[k+1]*B-D[k]*A-m[k+2]*W0*A*B)
  Q=[D[k+i]**3*(z[k+j]-z[k+l])*inv((m[k+j]*m[k+l])**2) for i,j,l in [(0,1,2),(1,2,0),(2,0,1)]]
  cubes.extend([Q[0]-Q[1],Q[0]-Q[2]])
 F=forces[1].drop(p)
 assert F.degree()==2
 L=forces[0]; A=sum((v*t**j for (i,j),v in L.items() if i),R.zero);B=sum((v*t**j for (i,j),v in L.items() if not i),R.zero)
 def at_root(g):
  O=R.zero
  for (i,j),v in g.items():O+=v*t**j*(-B)**i*A**(3-i)
  return O.drop(p)
 for y in [at_root(C) for C in cubes[:2]]+[C.drop(p) for C in cubes[2:]]:
  F=F.gcd(y)
 Z=[(m[(j+1)%3]*m[3+(j+2)%3]-m[(j+2)%3]*m[3+(j+1)%3])%P for j in range(3)]
 if len(set(Z))<3 or not all(Z):return F.degree(),None
 q=[m[3+i]**3*Z[i]**3*(Z[j]-Z[l])*inv((m[3+j]*m[3+l])**2)%P for i,j,l in [(0,1,2),(1,2,0),(2,0,1)]]
 return F.degree(), len(set(q))!=1

def nonzero_with_boundary(P,m,N,kind):
 inv=lambda x:pow(int(x)%P,-1,P)
 R,p,t=ring('p,t',GF(P))
 m0,a,b,c=m
 r=-(a+b*t)*inv(c); z=[0,1,t,r]
 D=3*(a+b*t*t+c*r*r);L=2*(N[1]+N[2]*t+N[3]*r);H=D*(t-r)
 P0=p*H
 Q0=N[0]*t*D-(a+b+c)*t*r*L-p*t*D*(1-r)
 G=[(N[i]*D-m[i]*z[i]*L*inv(2))*(t-r) for i in range(4)]
 edges=[(0,1,P0),(0,2,Q0),(0,3,G[0]-P0-Q0),(1,2,-G[3]-P0-Q0),(1,3,G[1]+G[3]+Q0),(2,3,G[2]+G[3]+P0)]
 F=[R.zero]*4
 for i,j,U in edges:
  W=U**3*(z[i]-z[j])*inv((m[i]*m[j])**2);F[i]+=W;F[j]-=W
 assert all(f.degree(p)==3 for f in F)
 H0=H.drop(p)
 res=[F[0].resultant(f).exquo(H0**9) for f in F[1:]]
 factor = [r.drop(p), H0**0, t.drop(p)**3][kind]
 res=[f.exquo(factor) for f in res]
 assert H0.degree()==3 and L.drop(p).degree()==1
 assert res[0].degree()==42-factor.degree()
 assert res[0].gcd(res[1]).gcd(res[2]).degree()==0

def main():
    count=[0,0,0,0]
    ZERO.__globals__['P']=P
    ZERO.__globals__['inv']=inv
    # Liftable nonzero seed pairs; alternative witnesses avoid modular coincidences.
    seeds=[(2,3),(2,5),(3,7),(4,5),(3,8)]
    for kind,(T,o) in enumerate([((0,1,2),0),((0,1,2),1),((1,2,3),2)]):
        ok=False
        for seed in seeds:
            m,n=sourced([2,3,5,7],T,o,seed)
            try:
                nonzero_with_boundary(P,m,n,kind)
                if ZERO(m)!=0:continue
            except (AssertionError,ZeroDivisionError):
                continue
            ok=True
            break
        assert ok,('A3',T,o)
        count[0]+=1
    for pair in combinations(range(4),2):
        T=pair+(4,)
        for o in T:
            ok=False
            for seed in seeds:
                m,n=sourced([2,3,5,7,11],T,o,seed)
                try:K4['four_aux_witness'](P,m,n)
                except (AssertionError,ZeroDivisionError):continue
                ok=True
                break
            assert ok,('A4',T,o)
            count[1]+=1
    for pair in combinations(range(5),2):
        T=pair+(5,)
        for o in T:
            ok=False
            for seed in seeds:
                m,n=sourced([2,3,5,7,11,13],T,o,seed)
                try:result=PATHS['two_triangle_witness'](P,m,n)
                except ZeroDivisionError:continue
                if result==(3,0):ok=True;break
            assert ok,('O3-A6-O3',T,o)
            count[2]+=1
    for o in range(3):
        ok=False
        for seed in seeds:
            m,n=sourced([2,3,5,7,11,13],(0,1,2),o,seed)
            try:result=split_six_aux(P,m,n[:3])
            except (AssertionError,ZeroDivisionError):continue
            if result==(0,True):ok=True;break
        assert ok,('split',o)
        count[3]+=1
    assert count==[3,18,30,3]
    print(f"F_{P}: {count}; sourced K4+A3, K4+A4, O3-A6-O3, split triangles",flush=True)


if __name__=='__main__':
    main()
