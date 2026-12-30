"""Hessian transverse to the gauge and equality family on a four-cube.
Use tiltprice.py, sharpforce.py and jacobiedge.py. No numerical eigensolver."""
from tiltprice import Jet,Q,need,add,scale,dot,sq,inv,mul,rot,flip,face,product,axes,combinations
from math import prod
from itertools import permutations
I=range(4)
pairs=list(permutations(I,2))
Srep=[(),(3,),(2,3)]
T={}
for i in range(3):
    j,k=(i+1)%3,(i+2)%3
    a=tuple(int(j==i)for j in range(3))
    T[i,3]=T[j,k]=a;T[3,i]=T[k,j]=scale(-1,a)
def terms(w,mode,a):
    d=w*w+3
    S=Srep[mode]
    E={};P={}
    def edge(x,i):
        if (x,i) in E:return E[x,i]
        ch=prod(x[k]for k in S)*(prod(x)if i in S else 1)
        b={j:a[i,j]*ch for j in I if i!=j}
        m=sum(b.values());n=sum(t*t for t in b.values())
        V=add(*(scale(x[i]*x[j]*Jet(1,2*d*b[j]),T[j,i])for j in b))
        q=scale(Jet(1,-2*m,6*m*m-2*d*n),(w,*V))
        need(sq(q)==Jet(d))
        E[x,i]=q;E[flip(x,i),i]=inv(q)
        return q
    def pl(x,i,j):
        if (x,i,j) not in P:
            def path(i,j):return mul(edge(x,i),edge(flip(x,i),j))
            r=mul(path(i,j),inv(path(j,i)))
            P[x,i,j]=r;P[x,j,i]=inv(r)
        return P[x,i,j]
    U=L=C=W=R=0
    W1=[0]*4;R1=[0]*4
    for x in [(1,1,1,1),(1,1,1,-1)]:
        U+=sum(sq(pl(x,i,j)[1:])[2]for i,j in combinations(I,2))
        L-=2*sum(pl(x,i,j)[0][2]for i,j in combinations(I,2))
        for tr in combinations(I,3):
            F=add(*(pl(x,j,k)[1:]for i,j,k in axes(tr)))
            b=add(scale(d,F),*(scale(-1,rot(edge(x,i),pl(flip(x,i),j,k)[1:]))
                  for i,j,k in axes(tr)))
            m=sq(F);r=dot(b,F)
            W+=m[2];R+=r[2]
            h=6-sum(tr)
            if not S or S==(h,):
                sign=prod(x[k]for k in S)
                W1[h]+=sign*m[1];R1[h]+=sign*r[1]
            y=[d*d-pl(x,j,k)[0]for i,j,k in axes(tr)]
            tri=(1,0,0,0)
            for i,j,k in axes(tr):
                z=flip(x,i)
                tri=mul(tri,add(mul(edge(z,i),edge(x,j)),scale(-1,mul(edge(z,j),edge(flip(z,j),i)))))
            C+=8*sum((y[i]*y[(i+1)%3])[2]for i in range(3))-12*d*tri[0][2]
    return U,L,C,W,R,sum((r-8*(w-1)*m)**2 for m,r in zip(W1,R1))
def prices(x,t):
    U,L,C,W,R,B=t
    d=x*x+3;p=Q(2*(x-1),d)
    T=8*p*(3+4*p)*U/(2*d**4*(1-2*p*p))
    TC=8*p*(3+4*p)*L/(2*d**2)
    Z=Q(C,2*d**4)
    H=(2*R+8*p*p*d*W)/(2*d**5*(1+p)**2)
    # sum over 8 facets, each first derivative has numerator divided by 2
    gap=Q(B,8*48*(x-1)**2*(x+1)**4*d**6)/(1+p)**3
    return T-H,T-H+gap,T-Z,TC-Z
def unit(i,mode):
    return {k:int(h==i)-int(mode==0 and h==11) for h,k in enumerate(pairs)}
def plus(a,b):return {k:a[k]+b[k]for k in pairs}
def matrix(fn,v):
    n=len(v)
    D=[fn(a)for a in v]
    R=len(D[0])
    M=[[[None]*n for _ in range(n)]for j in range(R)]
    for i in range(n):
        for h in range(R):M[h][i][i]=2*D[i][h]
        for j in range(i):
            t=fn(plus(v[i],v[j]))
            for h in range(R):M[h][i][j]=M[h][j][i]=t[h]-D[i][h]-D[j][h]
    return M
indices=((9,10,3,7,1),(9,3,1,11,6),(0,3,8,9,2,5))
def testunit(h,mode):
    if mode!=1:return unit(h,mode)
    i,j=pairs[h]
    if i==3:return unit(h,mode)
    v=[p for p in pairs if p[0]!=3 and (p[1]==3)==(j==3)]
    return {p:len(v)*int(h==k)-int(p in v)for k,p in enumerate(pairs)}
def vals(x,m,a):
    d=x*x+3;j=x**4-2*x*x+16*x+1
    den=384*d**4*j*(x-1)**2*(x+1)**10
    P=[q*den for q in prices(x,terms(x,m,a))]
    need(all(q.denominator==1 for q in P))
    return [int(q)for q in P]
def generate(m,ids=None):
    if ids is None:ids=indices[m]
    v=[testunit(j,m)for j in ids]
    return [matrix(lambda a:vals(x,m,a),v)for x in range(10,39)]
from math import factorial
def pmul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for k,y in enumerate(b):c[j+k]+=x*y
    while len(c)>1 and c[-1]==0:c.pop()
    return c
def inc(a,b,s=1):
    if len(a)<len(b):a.extend([0]*(len(b)-len(a)))
    for j,x in enumerate(b):a[j]+=s*x
    return a
def coeff(a):
    # forward Newton interpolant evaluated in x-10
    r=[];p=[1]
    for j in range(len(a)):
        t,b=divmod(a[0],factorial(j))
        need(b==0)
        inc(r,p,t)
        a=[y-x for x,y in zip(a,a[1:])]
        p=pmul(p,[-j,1])
    return r
def minors(t):
    n=len(t[0])
    A=[[coeff([b[i][j]for b in t])for j in range(n)]for i in range(n)]
    M=[[1]]
    for u in range(1,1<<n):
        z=u.bit_count()
        a=[]
        for i in range(n):
            if u>>i&1:
                v=u^(1<<i)
                inc(a,pmul(M[v],A[z-1][i]),(-1)**((v>>i).bit_count()))
        M.append(a)
        if not u&(u+1):yield a

if __name__=='__main__':
    for m in range(3):
        rows=generate(m)
        print("character",Srep[m],flush=True)
        for k,t in enumerate(zip(*rows)):
            ct=0
            for i,h in enumerate(minors(t),1):
                need(len(h)==25*i+1 and min(h)>0)
                ct+=len(h)
            print("test",k,"positive coefficients",ct,flush=True)
    print("all minors certified for x >= 10")
