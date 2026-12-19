"""Exact coupled triple-group and four-site potential tests on the K4 loci."""
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

from sympy import GF
from sympy.polys.fields import field
from sympy.polys.rings import ring

BASE=run_path(str(Path(__file__).with_name('verify-interior-k4-sourced-partners.py')))

def two_triangle_witness(P,m,n):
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
 G=nums[0]
 for a in nums[1:]:G=G.gcd(a)
 return nums[0].degree(),G.degree()

def check_paths():
    for sample,is_collinear in [('sphere_sample',False),('collinear_sample',True)]:
        p,m,n=BASE[sample]()
        count=0
        for absent in ((0,1),(1,2),(1,3)):
            slots=[i for i in range(6) if i not in absent]
            for prm in permutations(range(4)) if is_collinear else [tuple(range(4))]:
                ix=dict(zip(slots,prm))
                for eta in product((-1,1),repeat=4) if is_collinear else [(1,)*4]:
                    ok=False
                    for free in ((17,19),(23,29)):
                        h=dict(zip(absent,free))
                        masses=[m[ix[i]]*eta[ix[i]]%p if i in ix else h[i] for i in range(6)]
                        normal=[n[ix[i]] if i in ix else 0 for i in range(6)]
                        try:
                            out=two_triangle_witness(p,masses,normal)
                        except ZeroDivisionError:
                            continue
                        if out==(3,0):
                            ok=True
                            break
                    assert ok,(p,absent,prm,eta)
                    count+=1
        assert count==(1152 if is_collinear else 3)
        print(f"F_{p}: {count} O3--A6--O3 normal witnesses",flush=True)


def potential_check(p,sites,m,all_signs):
    R,T=ring('T',GF(p))
    B=[]
    for i in range(4):
        f=R(m[i]**2)
        for j in range(4):
            if i!=j:
                f*=T-sites[j]
        B.append(f)
    F=(2*sum(b*b for b in B)-sum(B)**2)**2-64*B[0]*B[1]*B[2]*B[3]
    assert F.degree()==12 and F.gcd(F.diff(T)).degree()==0
    for eta in product((-1,1),repeat=4) if all_signs else [(1,)*4]:
        M=sum(x*y for x,y in zip(m,eta))%p
        assert M
        centre=sum(x*y*z for x,y,z in zip(m,eta,sites))*pow(M,-1,p)%p
        assert centre not in sites and F.evaluate(T,centre)
    assert all(sum(s*x for s,x in zip(eta,m))%p for eta in product((-1,1),repeat=4))


def check_potentials():
    p,m,_=BASE['collinear_sample']()
    sites=[0]+[pow(x,-1,p) for x in (3,5,2*99+3)]
    potential_check(p,sites,m,True)
    p,m,_=BASE['sphere_sample']()
    a=(4,484,715,818)
    z,w=(0,1,131,377),(0,1,795,229)
    for i in range(4):
        for j in range(i):
            required=a[0]*a[1]*pow(a[i]*a[j]%p,-1,p)
            assert ((z[i]-z[j])*(w[i]-w[j])-required)%p==0
    for sites in (z,w):
        potential_check(p,sites,m,False)
    print("Degree-12 potential squarefreeness, nonsite centroids, and signed mass sums verified",flush=True)


if __name__=='__main__':
    check_potentials()
    check_paths()
