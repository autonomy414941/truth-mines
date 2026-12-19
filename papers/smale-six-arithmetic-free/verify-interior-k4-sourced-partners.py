"""Exact partner exclusion witnesses for sourced K4 with three auxiliary edges."""
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

from sympy import GF
from sympy.polys.rings import ring

def nonzero_normal_witness(P,m,N):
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
 assert all(f.degree()==42 for f in res)
 assert res[0].gcd(res[1]).gcd(res[2]).degree()==0

def four_aux_witness(P,m,N):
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
 GCD=Q
 for f in F[1:]:GCD=GCD.gcd(F[0].resultant(f))
 assert Q.degree()==2 and GCD.degree()==0

def sphere_sample():
    p=1009
    a=[4,484,715,818]
    roots={i*i%p:i for i in range(1,p)}
    assert sum(a)%p==3 and sum(x*x for x in a)%p==3
    assert len(set(a))==4 and all(x not in (0,1) for x in a)
    m=[(1-x)*pow(roots[x],-1,p)%p for x in a]
    n=[x*(1-x)%p for x in a]
    return p,m,n


def collinear_sample():
    p,t=1033,99
    y=t*(t-1)%p
    assert (y*y-2*y-1)%p==0 and (2*y-2)*(2*t-1)%p!=0
    invert=lambda x:pow(x%p,-1,p)
    s=[-5-7*invert(t*t),-12,5,7]
    ell=[2,3,5,2*t+3]
    masses=[x*invert(l*l)%p for x,l in zip(s,ell)]
    normal=[0]*4
    for i,j,sgn,br in [
        (0,1,1,1),(0,2,1,1),(0,3,1,1),
        (1,2,-1,-1),(1,3,-1,-t),(2,3,1,1-t),
    ]:
        weight=s[i]*s[j]*sgn*invert(ell[i]*ell[j]*br)%p
        normal[i]+=weight
        normal[j]+=weight
    normal=[x%p for x in normal]
    assert sum(normal)%p==0 and all(normal)
    return p,masses,normal


def main():
    zero=run_path(str(Path(__file__).with_name('verify-interior-zero-normal.py')))['sourced_zero_k4']
    for sample,signs,origins in [
        (sphere_sample,[(1,)*4],[0]),
        (collinear_sample,product((-1,1),repeat=4),range(4)),
    ]:
        p,m,n=sample()
        zero.__globals__['P']=p
        zero.__globals__['inv']=lambda x:pow(int(x)%p,-1,p)
        count=0
        for eta in signs:
            for j in origins:
                ix=[j]+[i for i in range(4) if i!=j]
                masses=[m[i]*eta[i]%p for i in ix]
                nonzero_normal_witness(p,masses,[n[i] for i in ix])
                assert zero(masses)==0
                count+=1
        print(f"F_{p}: {count} full-degree nonzero- and zero-normal witnesses",flush=True)

    p,m,n=collinear_sample()
    assert all((n[i]*m[j]-sgn*n[j]*m[i])%p for i in range(4)
               for j in range(i) for sgn in (-1,1))
    count=0
    for eta in product((-1,1),repeat=4):
        M=[x*y%p for x,y in zip(m,eta)]
        for o,a,b,e in permutations(range(4)):
            L=(M[a]+M[e])%p
            S=(L+M[b])%p
            F=(M[e]*S*n[b]+M[e]*M[b]*n[o]+3*L*S*n[e])%p
            theta_num=(M[b]*n[o]+2*L*S*n[e]*pow(M[e],-1,p))%p
            G=(theta_num**3*M[b]**3-M[o]**2*S*(S*n[o])**3)%p
            assert F or G
            count+=1
    assert count==384
    print(f"F_{p}: {count} sourced triangle normal/resonance witnesses",flush=True)

    for sample,is_collinear in [(sphere_sample,False),(collinear_sample,True)]:
        p,m,n=sample()
        count=0
        # Omit one of O,A,B,C. B and C are interchangeable.
        for absent in (0,1,2):
            slots=[i for i in range(5) if i!=absent]
            for prm in permutations(range(4)) if is_collinear else [tuple(range(4))]:
                ix=dict(zip(slots,prm))
                if is_collinear and absent in (0,1) and ix[2]>ix[3]:
                    continue
                signs=product((-1,1),repeat=4) if is_collinear else [(1,)*4]
                for eta in signs:
                    masses=[(m[ix[i]]*eta[ix[i]])%p if i in ix else 17 for i in range(5)]
                    normal=[n[ix[i]] if i in ix else 0 for i in range(5)]
                    four_aux_witness(p,masses,normal)
                    count+=1
        assert count==(768 if is_collinear else 3)
        print(f"F_{p}: {count} four-auxiliary conic quotient witnesses",flush=True)


if __name__=='__main__':
    main()
