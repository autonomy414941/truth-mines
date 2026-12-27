"""Conjugate pairs, the unique odd root and the class it detects.
Use gp -fq gausspair15.gp on a fresh gauss15.txt first.
These are finite arithmetic and negative control tests."""
import ast,sys
from math import gcd
from sympy import primerange
from itertools import product
from sievepoints15 import point_group,add,mul

def factor(D,l,p):
    j=next(i for i in range(3) if l[i]%p)
    c=l[j];k,h=(i for i in range(3) if i!=j)
    v,w=[0]*3,[0]*3
    v[k]=c;v[j]=-l[k];w[h]=c;w[j]=-l[h]
    def F(v):
        z,x,y=v
        return z*(y*y+D*x*z)-x**3
    A=F(v);E=F(w);b=F([s+t for s,t in zip(v,w)])-A-E
    d=F([s-t for s,t in zip(v,w)])-A+E
    assert (b+d)%2==0
    return v,w,[A,(b-d)//2,(b+d)//2,E]
def norm(x,p):
    a=next(i for i in x if i%p)
    return tuple(i*pow(a,-1,p)%p for i in x)
def roots(f,p,v,w):
    def rr(f,t):
        a,b,c,d=f
        if ((a*t+b)*t+c)*t+d: # avoid the common integer zero
            if (((a*t+b)*t+c)*t+d)%p:return 0
        if ((3*a*t+2*b)*t+c)%p:return 1
        if (3*a*t+b)%p:return 2
        return 3
    R=[(norm([x*t+y for x,y in zip(v,w)],p),r) for t in range(p) if (r:=rr(f,t))]
    if rr(f[::-1],0):R.append((norm(v,p),rr(f[::-1],0)))
    return R
def levels(f,p,J):
    ans=[0]*J
    for i in range(2):
        a,b,c,d=f if not i else f[::-1]
        q=1
        alive=[0]
        for j in range(J):
            B=[]
            for k in alive:
                for g in range(1 if i and j==0 else p):
                    r=k+g*q
                    if (((a*r+b)*r+c)*r+d)%(p*q)==0:B.append(r)
            ans[j]+=len(B)
            alive=B;q*=p
    return ans

def point(D,r,p):
    a,b,c=norm(r,p)
    R=(b,c) if a else None
    assert R is None or (R[1]**2-R[0]**3+D*R[0])%p==0
    return R

def testline(D,l,r,e,p,do_lift):
    v,w,f=factor(D,l,p)
    R=roots(f,p,v,w)
    odd=[P for P,a in R if a%2]
    if p%4==3:
        assert odd==[norm(r,p)],(D,l,r,p,R)
    elif e==2:assert sum(j for _,j in R)==3
    assert norm(r,p) in [P for P,j in R]
    if do_lift:
        J=5 if p<=7 else 4
        b=levels(f,p,J)
        assert b[0]==len(R)
        if p%4==3:
            # Truncation loses only the discs still at depth >=J.
            N=sum((-1)**j * b[j-1]*p**(J-j) for j in range(1,J+1))
            assert abs((p+1)*N+p**J)<=(p+1)*b[-1]
        else:
            # Nonnegative tails. Where all three roots are simple
            # the tail is a geometric series.
            N=sum(b[j-1]*p**(J-j) for j in range(1,J+1))
            assert (p-1)*N<=3*p**J
            if len(R)==3:assert b==[3]*J
    return int(any(j>1 for _,j in R)),int(len(R)>1),len(odd)
def detect(D,d,A):
    basis=list(product(range(d),repeat=2))
    sig={a:[] for a in basis};used=[]
    for p in primerange(3,16000):
        if p%4!=3 or (p+1)%d:continue
        E=point_group(D,p);assert len(E)==p+1
        T={mul(D,p,d,P) for P in E}
        assert len(T)*d==len(E)
        tab={}
        for P in E:
            if P in tab:continue
            i=len(tab)
            for Q in T:tab[add(D,p,P,Q)]=i
        toP=lambda P:(P[0]%p,P[1]%p)
        for v in sig:
            x=add(D,p,mul(D,p,v[0],toP(A[0])),mul(D,p,v[1],toP(A[1])))
            sig[v].append(tab[x])
        used.append(p)
        if len(set(tuple(a) for a in sig.values()))==d*d:
            print("detected",D,d,used);return
    raise AssertionError("inert bound too low")
def norm_check(D,A):
    T=tuple((x*b,y,b**3) for x,y,b in A)
    nothalf=[False]*3
    for p in [5,13]:
        E=point_group(D,p)
        H={mul(D,p,2,P) for P in E}
        for j,(x,y,z) in enumerate(T):
            P=(x*pow(z,-1,p)%p,y*pow(z,-1,p)%p)
            assert P in E
            nothalf[j]|=P not in H
    assert all(nothalf)
    print("nonzero trace classes",D,nothalf)

if __name__=='__main__':
    norm_check(17,[(17,68,1),(17,17,2),(49,-224,3)])
    norm_check(1156,[(153,-867,2),(289,4335,2),(16337,-2069529,8)])
    for D,A in [(17,[(-4,2),(-1,4)]),(1156,[(-16,120),(-2,48)])]:
        for d in (3,5,7,9,15,25):detect(D,d,A)
    n=repeat=lift=collision=false_split=several=0
    seen=set()
    for line in open('gauss15.txt'):
        D,l,r,e=ast.literal_eval(line)
        if (D,tuple(l)) in seen:continue
        seen.add((D,tuple(l)))
        assert gcd(*l)==gcd(*r)==1 and sum(a*b for a,b in zip(l,r))==0
        repeat+=int(e==1)
        for p in [3,5,7,11,13,19,23,29,31,43,47]:
            dl=p<=13 and (e==1 or len(seen)%17==0)
            a,b,k=testline(D,l,r,e,p,dl)
            n+=1;lift+=dl;collision+=a
            if p%4==1:false_split+=k!=1
            else:several+=b
    print("distinct lines",len(seen),"real tangent",repeat,"reductions",n,"deep",lift,
          "collisions",collision,"inert multiple supports",several,"split failures",false_split)
    assert several and false_split and repeat
