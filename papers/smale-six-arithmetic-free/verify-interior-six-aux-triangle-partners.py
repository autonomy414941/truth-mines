"""Exact witness for split-triangle rivals of a literal O3+A6 detector."""
from itertools import permutations, combinations
from sympy import GF
from sympy.polys.rings import ring
from sympy.polys.fields import field

P=1009
R,H,t=ring('H,t',GF(P))
inv=lambda x:pow(int(x)%P,-1,P)

def sample(c,k,split=None):
    u,v,w=c
    delta=[w*w-v*v,u*u-w*w,v*v-u*u]
    edge=[di*ci*ci for di,ci in zip(delta,c)]
    assert sum(delta)==sum(edge)==0
    a=[inv(di*di*ci**3) for di,ci in zip(delta,c)]
    if split is not None:
        k=-delta[2]*inv(a[2])%P
    b=[(k*ai+di)%P for ai,di in zip(a,delta)]
    z=[0,-delta[2],delta[1]]
    mean=sum(x*y for x,y in zip(a,z))*inv(sum(a))
    z=[(x-mean)%P for x in z]
    assert len(set(z))==3 and all(z)
    f=sum(edge[l]*inv(z[0]-z[j]) for j,l in ((1,2),(2,1)))
    mu=-delta[0]*inv(f)%P
    for i in range(3):
        assert (sum(mu*edge[3-i-j]*inv(z[i]-z[j]) for j in range(3) if j!=i)+delta[i])%P==0
    N=[(k*a[i]*z[i]*inv(2)-mu*edge[i])%P for i in range(3)]
    if split is None:
        N += [-b[i]*z[i]*inv(2)%P for i in range(3)]
    else:
        assert b[2]==0
        b=[split,(b[0]-split)%P,b[1]]
        N += [-bi*z[i]*inv(2)%P for bi,i in zip(b,(0,0,1))]
    assert (sum(N[:3])%P,sum(N[3:])%P)==(0,0)
    return a+b,N

def three_rows(m):
    z=[(m[(i+1)%3]*m[3+(i+2)%3]-m[(i+2)%3]*m[3+(i+1)%3])%P for i in range(3)]
    if len(set(z))!=3:
        return False
    for off in (0,3):
        q=[(m[off+i]*m[off+j])**2*inv(z[i]-z[j])%P for i,j in ((0,1),(1,2),(2,0))]
        if (sum(q)**3-27*q[0]*q[1]*q[2])%P:
            return True
    return False

def two_rows(m,n,boundary):
    V=-sum(m[:3])*inv(sum(m[3:]))%P
    z=[R.one,t,-(m[0]+m[1]*t)*inv(m[2]),R.one,t,-(m[3]+m[4]*t)*inv(m[5])]
    D=[H*n[i]-m[i]*z[i]*(1 if i<3 else V)*inv(2) for i in range(6)]
    force=[]; cubes=[]
    for j,w in ((0,1),(3,V)):
        A=z[j+2]-z[j]
        B=z[j+2]-z[j+1]
        force.append(-D[j+1]*B-D[j]*A-m[j+2]*w*A*B)
        cube=[D[j+i]**3*(z[j+k]-z[j+l])*inv((m[j+k]*m[j+l])**2)
              for i,k,l in ((0,1,2),(1,2,0),(2,0,1))]
        cubes.extend([cube[0]-cube[1],cube[0]-cube[2]])
    G=force[0].resultant(force[1])
    if G.degree()!=3:
        return False
    if boundary:
        G=G.exquo((z[5]-1).drop(H))
    for F in force:
        A=sum(v*t**j for (i,j),v in F.items() if i==1)
        B=sum(v*t**j for (i,j),v in F.items() if i==0)
        for C in cubes:
            S=sum(v*t**j*(-B)**i*A**(3-i) for (i,j),v in C.items()).drop(H)
            G=G.gcd(S)
    return G.degree()==0

def cubic(m):
    x,y,v,h,o,d=m
    return (sum(m)*(h*x-y*v)+h*o*d)%P!=0

def cube_mix(m):
    x,y,h,v,e,d=m
    A=x*x*(x+y+h)%P
    B=v*v*(v+e)%P
    C=A*B*inv(sum(m[:-1])*d*d)%P
    return ((C-A-B)**3-27*A*B*C)%P!=0

def path_polynomials(P,m,n,boundary):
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
 assert G.degree()==3
 if boundary==1:G=G.exquo((k-l).numer)
 if boundary==2:G=G.exquo((r-s).numer)
 if boundary==3:G=G.exquo((1-l).numer)
 if boundary==4:G=G.exquo((1-s).numer)
 assert G.degree()==(2 if boundary else 3)
 for a in nums[1:]:G=G.gcd(a)
 return G.degree()==0

def path_six(m,n,boundary):
    try:
        return path_polynomials(P,m,n,boundary)
    except (ZeroDivisionError,AssertionError):
        return False

def pure_split(m,n):
    return any(sum((m[j]*m[k])**2*inv(pow(n[i],3,P))
                   for i,j,k in ((q,q+1,q+2),(q+1,q+2,q),(q+2,q,q+1)))%P
               for q in (0,3))

def run(two=False):
    samples=[]
    for c in ((3,1,2),(4,1,2),(5,2,3),(6,1,3),(7,2,4)):
        for k in (100,203,307,401):
            try: m,n=sample(c,k,k if two else None)
            except (ValueError,AssertionError):continue
            if all(m) and all(n):samples.append((m,n,c,k))
    subset_cases=[I for s in range(1,6) for I in combinations(range(6),s) if I not in ((0,1,2),(3,4,5))]
    subsets=sum(any(sum(n[i] for i in I)%P for _,n,_,_ in samples) for I in subset_cases)
    bad3=[]; bad2=[]
    for q in permutations(range(3,6)):
        if not any(three_rows([m[i] for i in (0,1,2)+q]) for m,_,_,_ in samples):
            bad3.append(q)
    for p in permutations(range(3)):
        if p[0]>p[1]:continue
        for q in permutations(range(3,6)):
            ix=p+q
            if not any(two_rows([m[i] for i in ix],[n[i] for i in ix],two and ix in ((0,1,2,3,5,4),(0,1,2,4,5,3))) for m,n,_,_ in samples):
                bad2.append(ix)
    assert any(pure_split(m,n) for m,n,_,_ in samples)
    paths=[]
    for f in (cubic,cube_mix,path_six):
        bad=[]
        for ix in permutations(range(6)):
            def test(m,n):
                mm=[m[i] for i in ix]
                nn=[n[i] for i in ix]
                try:
                    boundary=0
                    if two and ix[0]==0 and ix[5]==5:
                        if set(ix[1:3])=={1,2} and set(ix[3:5])=={3,4} and ix[1]==1:
                            boundary=1
                        if set(ix[1:3])=={3,4} and set(ix[3:5])=={1,2} and ix[3]==1:
                            boundary=2
                    return f(mm,nn,boundary) if f is path_six else f(mm)
                except ZeroDivisionError:
                    return False
            if not any(test(m,n) for m,n,_,_ in samples):
                bad.append(ix)
        paths.append(bad)
    print('paths failures',[(len(b),b[:10]) for b in paths],flush=True)
    print(two,len(samples),subsets,len(subset_cases),bad3,bad2,flush=True)
    assert not any(paths) and not bad3 and not bad2 and subsets==len(subset_cases)
if __name__=='__main__':
    run()
    run(True)
