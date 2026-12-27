"""Independent finite checks of conditional ideal averages and the dual cubic projection."""
from hilb15 import *
from collections import defaultdict
from math import sqrt
@cache
def flags1(w,p,j,y):
    f=cubic(w,p,1,j,y)
    if f==None:return (1,2,2,1)
    D,C,B=f
    simple=0;r=0
    for x in range(p):
        if (x**3+B*x*x+C*x+D)%p==0:
            r+=1
            if (3*x*x+2*B*x+C)%p:simple+=1
    return (1,r-1,r-1,0 if simple<r else -1 if r==1 else 1)
def conditional(w,p,K):
    n=0
    for k in range(1,K+1):
        m=defaultdict(int)
        for j,y in projective(3,p,k):
            y1=tuple(a%p for a in y)
            m[(j,y1)]+=count(p,k,cubic(w,p,k,j,y))
        for j,y1 in m:
            target=sum(flags1(w,p,j,y1)[k-2*a-3*b-c] for a in range(k//2+1)
                       for b in range((k-2*a)//3+1) for c in range(k-2*a-3*b+1) if k-2*a-3*b-c<=3)
            assert m[(j,y1)]==target*p**(2*k-2),(j,y1,flags1(w,p,j,y1),target,m[(j,y1)])
        n+=len(m)
    return n
def radon(w,p,strict=True):
    allvec=list(projective(3,p,1))
    m=sum(pol(w,v)%p==0 for _,v in allvec)
    ap=p+1-m
    s=[0,0,0,0]
    maxerr=0
    bad=[]
    for j,y in allvec:
        for i,z in enumerate(flags1(w,p,j,y)):s[i]+=z
    assert s==[p*p+p+1,p-(p+1)*ap,p-(p+1)*ap,ap*ap-p],(w,p,s)
    for j,x in allvec:
        n=r=e=0
        for v in [i for i in range(3) if i!=j][:1]:
            b=3-j-v
            for i in range(p+1):
                y=[0]*3
                y[b],y[v]=(i,1) if i<p else (1,0)
                y[j]=(-y[b]*x[b]-y[v]*x[v])%p
                y=tuple(y)
                k=next(h for h in range(3) if y[h])
                z=pow(y[k],-1,p)
                yy=tuple(a*z%p for a in y)
                n+=1
                z=flags1(w,p,k,yy)
                r+=z[1];e+=z[3]
        assert n==p+1
        if pol(w,x)%p==0:
            assert r==m-1 and e in {-ap,-ap-1},(p,x,m,r,e)
        else:
            assert r==-ap
            maxerr=max(maxerr,abs(e)/sqrt(p))
            if abs(e)>4*sqrt(p)+6:
                bad.append((x,e))
    if strict:assert not bad,(w,p,bad)
    return len(allvec),maxerr,bad
if __name__=='__main__':
    print('lift checks',sum(conditional(w,p,k) for w,p,k in [
       ((0,0,1,-1,0),2,6), ((0,-1,1,-10,-20),2,5),
       ((0,0,0,-34**2,0),3,4),((0,-1,1,-10,-20),3,4),
       ((0,0,0,-34**2,0),5,3),((0,-1,1,-10,-20),5,3),
       ((0,0,1,-1,0),7,2),((0,0,0,-34**2,0),11,2)]))
    for w in [(0,0,0,-34**2,0),(0,0,0,-3026**2,0),(0,0,1,-1,0)]:
        rows=[radon(w,p) for p in [5,7,11,13,19,23,29,31,41,43,47]]
        print(w,'lines',sum(x[0] for x in rows),'error ratio',max(x[1] for x in rows))
    # Geometrically cyclic projection for a j=0 cubic.
    for p in [43,47]:
        print('j=0',p,radon((0,0,0,0,1),p,False)[2])
