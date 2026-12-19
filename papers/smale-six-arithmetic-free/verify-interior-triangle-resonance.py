"""Exact finite-field nonidentity witnesses on a three-mass resonance."""
from sympy.polys.rings import ring
from itertools import combinations
from sympy import GF
from sympy.polys.fields import field
from collections import Counter
P=1009
inv=lambda x: pow(int(x)%P,-1,P)
K,r=field('r',GF(P))

def six_aux_path(T, neg, baseline, seed):
 m=baseline[:]
 rest=sorted(set(T)-{neg})
 xx,yy=seed
 n=[K.zero]*6
 for j,q in zip(rest+[neg],[xx,yy,-xx-yy]):
  n[j]=K(q)
  m[j]=pow(q*q,-1,P)
 x,y,h,v,j,e=map(K,m)
 B=sum(m)
 k=1+B/(e*(r-1))
 s=-(x+v+j+(y+e)*r)/h
 l=-(x+y+h+(v+e)*k)/j
 la=e*r*k/(2*n[5])
 DY=la*n[1]-y*r/2
 DH=la*n[2]-h*s/2
 DV=la*n[3]-v*k/2
 DJ=la*n[4]-j*l/2
 F=[]
 for zz,DD,mm in [((1,r,s),(-DY-DH,DY,DH),(x,y,h)),((1,k,l),(-DV-DJ,DV,DJ),(x,v,j))]:
  a,b,c=zz;d0,d1,d2=DD;m0,m1,m2=mm
  F.append(-d1*(c-b)-d0*(c-a)-m2*(c-a)*(c-b))
  q=[DD[q]**3*(zz[j]-zz[l])/(mm[j]*mm[l])**2 for q,j,l in [(0,1,2),(1,2,0),(2,0,1)]]
  F.extend([q[0]-q[1],q[0]-q[2]])
 nums=[(f*(r-1)**k).numer for f,k in zip(F,[1,3,3,2,4,4])]
 assert all((f*(r-1)**k).denom.degree()<=0 for f,k in zip(F,[1,3,3,2,4,4]))
 G=nums[0]
 for a in nums[1:]:G=G.gcd(a)
 return nums[0].degree(),G.monic()

def four_aux_clique(T,neg,base,seed):
 R,p,t=ring('p,t',GF(P))
 m=base[:];N=[0]*5
 plus=sorted(set(T)-{neg})
 for j,x in zip(plus+[neg],list(seed)+[-sum(seed)]):
  m[j]=inv(x*x);N[j]=x
 zA=2*N[4]*inv(m[4])%P
 z=[0,zA,t,-((m[1]+m[4])*zA+m[2]*t)*inv(m[3])]
 L=[sum(m[1:]),m[1]+m[4],m[2],m[3]]
 D=[N[i]-m[i]*z[i]*inv(2) for i in range(4)]
 Q=sum((D[i]*z[i]-L[i]*z[i]**2 for i in range(1,4)),R.zero).drop(p)
 H=zA*(t-z[3]); X=p*H; Y=D[0]*zA*t - L[0]*zA*t*z[3] - p*t*(zA-z[3])
 G=[x*H for x in D]
 data=[(0,1,X),(0,2,Y),(0,3,G[0]-X-Y),(1,2,-G[3]-X-Y),(1,3,G[1]+G[3]+Y),(2,3,G[2]+G[3]+X)]
 F=[R.zero]*4
 for i,j,U in data:
  W=U**3*(z[i]-z[j])*inv((m[i]*m[j])**2);F[i]+=W;F[j]-=W
 assert all(f.degree(p)==3 for f in F)
 GCD=Q
 for f in F[1:]:GCD=GCD.gcd(F[0].resultant(f))
 return Q.degree(),GCD.degree()

def split_six_aux(neg,seed,base):
 R,p,t=ring('p,t',GF(P))
 xs=list(seed)
 xs.insert(neg,-sum(seed))
 m=[inv(x*x) for x in xs]+base[:]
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

def three_aux_clique(T,neg,base,seed):
 R,p,t=ring('p,t',GF(P))
 m=base[:];N=[0]*4
 plus=sorted(set(T)-{neg})
 for j,x in zip(plus+[neg],list(seed)+[-sum(seed)]):
  m[j]=inv(x*x);N[j]=x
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
 e=1 if 0 in T else 3
 res=[F[0].resultant(f).exquo(H0**9*L.drop(p)**e) for f in F[1:]]
 G=res[0].gcd(res[1]).gcd(res[2])
 return all(f.degree()==42-e for f in res),G.degree()

def main():
    counts=[]
    n=0
    for pair in combinations(range(5),2):
        for neg in pair+(5,):
            assert six_aux_path(pair+(5,),neg,[2,3,5,7,11,13],[2,3])==(3,K.ring.one)
            n+=1
    counts.append(n)
    n=0
    for pair in combinations(range(4),2):
        for neg in pair+(4,):
            assert four_aux_clique(pair+(4,),neg,[2,3,5,7,11],[2,3])==(2,0)
            n+=1
    counts.append(n)
    for neg in range(3):
        assert split_six_aux(neg,[2,3],[7,11,13])==(0,True)
    counts.append(3)
    for T in combinations(range(4),3):
        for neg in T:
            assert three_aux_clique(T,neg,[2,3,5,7],[2,3])==(True,0)
    counts.append(12)
    assert counts==[30,18,3,12]
    print("F_1009: 30 six-aux paths, 18 sourced K4 patterns, 3 split-clique patterns, and 12 sourced-three-aux K4 patterns")


if __name__=="__main__":
    main()
