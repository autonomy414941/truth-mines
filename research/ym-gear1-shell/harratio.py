"""One-shell scalar ratio bounds and a witness inside the potential budget."""
from itertools import product,combinations_with_replacement
from fractions import Fraction as Q
from functools import lru_cache
def need(x):
    if not x:raise ArithmeticError()
def nat(x):return (x[0],)+tuple(sorted(map(abs,x[1:])))
def step(s,i,d):
    return nat(s[:i]+(s[i]+d,)+s[i+1:])
def graph(n):
    X=[(a,)+t for a in range(-n,n+1)for t in combinations_with_replacement(range(n+1),3)]
    index={z:i for i,z in enumerate(X)}
    adj=[[index.get(step(z,i,d),len(X))for i,d in product(range(4),(-1,1))]for z in X]
    side=[j for j,p in enumerate(adj)if len(X)in p]
    return X,adj,side,index
def get(n,p,r,B=1550,K=10**15,maxit=1200):
    X,adj,side,index=graph(n)
    demand=[0]*len(X)
    for j,v in zip([0,1,-1],p):demand[index[(j,0,0,0)]]=v*K
    T=[-K*25]*len(X)+[0]
    for it in range(maxit):
        changes=0
        for k,(a,b,c,d,e,f,g,h)in enumerate(adj):
            v=T[a]+T[b]+T[c]+T[d]+T[e]+T[f]+T[g]+T[h]+demand[k]+r
            v=(1000*v)//(8000-B)if v>0 else v//8
            if it>50:v+=(v-T[k])*3//5
            changes=max(changes,abs(v-T[k]));T[k]=v
        if changes<r//10:break
    # The next two tests alone certify the stencil.
    check=max(T[k]for k in side)
    need(check<0 and T[-1]==0)
    err=min(1000*(8*T[i]-sum(T[j]for j in ls)-demand[i])-B*max(0,T[i])
            for i,ls in enumerate(adj))
    need(err>0)
    print('dual',n,p,it,check,err)
def kernel(M):
    C=[[1]]
    for _ in range(M):
        v=C[-1]
        C.append([1]+[a+b for a,b in zip(v,v[1:])]+[1])
    def binom(n,k):
        return C[n][k//2] if k%2==0 and 0<=k<=2*n else 0
    @lru_cache(None)
    def plane(x,y):
        return [binom(n,n+x+y)*binom(n,n+x-y)for n in range(M+1)]
    @lru_cache(None)
    def compute(d):
        x,y=plane(*d[:2]),plane(*d[2:])
        h=0
        for n in range(M+1):
            c=sum(C[n][j]*x[j]*y[n-j]for j in range(n+1))
            if n==M:return h,c
            h=h*8+c
    _,p=compute((0,)*4)
    def pair(x,y):
        d=tuple(sorted(abs(i-j)for i,j in zip(x,y)))
        t,_=compute(d)
        delta=sum(j*j for j in d)*p
        need(8*t>=delta)
        return 8*t-delta,8*t
    return pair,8**(M+1)
def witness(M=256):
    a=Q('.999');w=Q('1.54')
    p=a*w/(8+a*w)
    m2=4*p*p*(1-p*p);u2=6*m2
    need(0<p<Q(1,2) and m2<Q('.3195')**2)
    X=[x for x in product(range(-3,1),range(-2,3),range(-2,3),range(-2,3))
       if (x[0]+1)**2+2*sum(t*t for t in x[1:])<=4]
    need(len(X)==34 and 34*u2*(1+u2/24)<24*Q('3.14159')**2/11)
    zero=(0,0,0,0);e=(1,0,0,0)
    K,den=kernel(M)
    Z=sorted(set(map(nat,X)))+[e]
    ids={z:i for i,z in enumerate(Z)}
    fac=den*w.denominator
    mats=[]
    for t in range(2):
        H=[]
        for z in Z:
            row=[0]*len(Z)
            for x in X:row[ids[nat(x)]]+=K(z,x)[t]*w.numerator
            H.append(row)
        mats.append(H)
    unit=10**13;bounds=[]
    for t,H in enumerate(mats):
        v=[unit]*len(Z)
        def mv(v):return [sum(a*b for a,b in zip(row,v))for row in H]
        for _ in range(200):v=[unit+q//fac for q in mv(v)]
        if t:v=[y+100000 for y in v]
        if t:
            # choose a supersolution by scaling up, preserving strict slack in every row
            v=[y*100001//100000 for y in v]
        slack=[q+fac*(unit-y) for q,y in zip(mv(v),v)]
        need(min(v)>0 and (max(slack)<0 if t else min(slack)>=0))
        bounds.append(v)
    lo=bounds[0][ids[zero]];hi=bounds[1][-1]
    print("matrix",len(Z),"iteration",lo,hi,"ratio >",lo*10000//hi,"/ 10000")
    need(10000*lo>20313*hi)
if __name__=='__main__':
    witness()
    p=Q(".1618854")
    need(4*p*p*(1-p*p)>Q(".3195")**2 and 8*p/(1-p)/Q(".998")<Q("1.55"))
    for v in [(-2592,1000,0),(-2125,1000,-1000),(-3162,1000,1000),(1005,-1000,-1000)]:
        get(7,v,10000000)
