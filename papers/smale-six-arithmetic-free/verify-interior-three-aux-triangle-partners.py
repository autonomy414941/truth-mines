"""Finite nonidentity witnesses for the outgoing three-auxiliary triangle detector."""
from itertools import permutations
from pathlib import Path
from runpy import run_path

from sympy import GF
from sympy.polys.fields import field
from sympy.polys.rings import ring

HERE=Path(__file__).parent
K4=run_path(str(HERE/'verify-interior-k4-sourced-partners.py'))
PATHS=run_path(str(HERE/'verify-interior-k4-multiple-partners.py'))
ZERO=run_path(str(HERE/'verify-interior-zero-normal.py'))['sourced_zero_k4']
P=1009
inv=lambda x:pow(x%P,-1,P)


def nonzero_with_boundary(P,m,N,has_boundary):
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
 assert H0.degree()==3 and L.drop(p).degree()==1
 factor=(r-1).drop(p) if has_boundary else H0**0
 res=[f.exquo(factor) for f in res]
 assert all(f.degree()==42-factor.degree() for f in res)
 assert res[0].gcd(res[1]).gcd(res[2]).degree()==0

def four_aux_with_boundary(P,m,N,has_boundary):
 inv=lambda x:pow(int(x)%P,-1,P)
 R,p,t=ring('p,t',GF(P))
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
 assert Q.degree()==2
 GCD=Q.exquo(t.drop(p)) if has_boundary else Q
 for f in F[1:]:GCD=GCD.gcd(F[0].resultant(f))
 assert GCD.degree()==0

def saturated_two_triangle_witness(P,m,n):
 K,r=field('r',GF(P))
 n=list(map(K,n))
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
 G=nums[0].exquo((r-1).numer)
 for i,a in enumerate(nums[1:],1):G=G.gcd(a.exquo((r-1).numer**3) if i<=2 else a)
 assert nums[0].degree()==3
 return 3,G.degree()
def main():
    o,a,b,e,h=823,2,3,4,381
    L=a+e
    S=L+b
    assert (h**3-a*a*L)%P==0
    assert (o*o*S*(b+h)**3-a*a*L*b**3)%P==0
    assert (3*h*h*2*o)%P!=0
    x=b*inv(S)%P
    th=h*inv(b+h)%P
    m=[o,a,b,e]
    n=[-1,(1-th+a*inv(2*L)*(x-th))%P,(th-(x-th)*inv(2))%P,e*inv(2*L)*(x-th)%P]
    assert sum(n)%P==0 and all(v%P for v in n)
    assert all((n[i]+n[j])%P and (n[i]*m[j]-n[j]*m[i])%P
               for i in range(4) for j in range(i))
    ZERO.__globals__['P']=P
    ZERO.__globals__['inv']=inv
    count=[0,0,0]
    for j in range(4):
        ix=[j]+[i for i in range(4) if i!=j]
        nonzero_with_boundary(P,[m[i] for i in ix],[n[i] for i in ix],j==0)
        assert ZERO([m[i] for i in ix])==0
        count[0]+=1
    for absent in (0,1,2):
        slots=[i for i in range(5) if i!=absent]
        for order in permutations(range(4)):
            ix=dict(zip(slots,order))
            if absent in (0,1) and ix[2]>ix[3]:
                continue
            four_aux_with_boundary(P,[m[ix[i]] if i in ix else 17 for i in range(5)],
                                  [n[ix[i]] if i in ix else 0 for i in range(5)],
                                  (absent,order) in ((0,(1,0,2,3)),(2,(0,1,2,3))))
            count[1]+=1
    for absent in ((0,1),(1,2),(1,3)):
        slots=[i for i in range(6) if i not in absent]
        for order in permutations(range(4)):
            ix=dict(zip(slots,order))
            ok=False
            for pair in ((17,19),(23,29)):
                free=dict(zip(absent,pair))
                masses=[m[ix[i]] if i in ix else free[i] for i in range(6)]
                normal=[n[ix[i]] if i in ix else 0 for i in range(6)]
                try:
                    replay=(saturated_two_triangle_witness if absent==(1,2) else PATHS['two_triangle_witness'])
                    result=replay(P,masses,normal)
                except ZeroDivisionError:
                    continue
                if result==(3,0):
                    ok=True
                    break
            assert ok,(absent,order)
            count[2]+=1
    assert count==[4,48,72]
    print(f"F_{P}: {count}; sourced K4+A3, K4+A4, and O3-A6-O3",flush=True)


if __name__=='__main__':
    main()
