"""Integer sign checks on boxes. Scalar polynomial coefficients are rational."""
from fractions import Fraction as Q
from itertools import product
from math import comb,lcm
def need(x,*msg):
    if not x:raise ArithmeticError(*msg)
def add(A,i,x):A[i]=A.get(i,0)+x
def conv(k):return k if isinstance(k,P) else P({(0,)*P.n:k})
class P(dict):
    n=5
    def __init__(self,t):super().__init__({i:v for i,v in t.items()if v})
    def __add__(A,B):
        c=A.copy()
        for i,x in conv(B).items():add(c,i,x)
        return P(c)
    __radd__=__add__
    def __neg__(A):return P({i:-x for i,x in A.items()})
    def __sub__(A,B):return A+-conv(B)
    def __rsub__(A,B):return B+-A
    def __mul__(A,B):
        if not isinstance(B,P):return P({i:x*B for i,x in A.items()})
        c={}
        for i,x in A.items():
            for j,y in B.items():add(c,tuple(k+l for k,l in zip(i,j)),x*y)
        return P(c)
    __rmul__=__mul__
    def __truediv__(A,k):return A*(Q(1)/k)
    def __pow__(A,n):
        need(n>=0)
        if n==0:return conv(1)
        if n==1:return A
        t=A**(n//2)
        return t*t*A if n%2 else t*t
    def subst(A,B):
        C=P({})
        for i,x in A.items():
            y=conv(x)
            for j,k in zip(B,i):
                if k:y*=j**k
            C+=y
        return C
def variables(n):
    P.n=n
    return tuple(P({tuple(int(k==j)for j in range(n)):1})for k in range(n))
def projective(F,axis,order=2):
    C={}
    for i,x in F.items():
        t=sum(i)-order
        need(t>=0)
        idx=list(i)
        idx[axis]=t
        add(C,tuple(idx),x)
    return P(C)
def array(F):
    # degree tensor, lexicographic order. Clear all denominators simultaneously.
    d=tuple(map(max,zip(*F)))
    r=tuple(x+1 for x in d)
    L=lcm(*(x.denominator for x in F.values()))
    T=[int(F.get(i,0)*L)for i in product(*(range(t)for t in r))]
    m=len(T)
    for n in d:
        m//=n+1
        K=lcm(*(comb(n,j)for j in range(n+1)))
        B=[[comb(i,j)*(K//comb(n,j))for j in range(i+1)]for i in range(n+1)]
        for base in range(0,len(T),m*(n+1)):
            for k in range(base,base+m):
                a=T[k:k+m*(n+1):m]
                T[k:k+m*(n+1):m]=[sum(x*y for x,y in zip(w,a))for w in B]
    return T,d
def half(T,d,i):
    n=d[i];m=1
    for u in d[i+1:]:m*=u+1
    A=[0]*len(T);B=A.copy()
    for base in range(0,len(T),m*(n+1)):
        for k in range(base,base+m):
            c=T[k:k+m*(n+1):m]
            for j in range(n,-1,-1):
                A[k+(n-j)*m]=c[0]<<j;B[k+j*m]=c[-1]<<j
                c=[a+b for a,b in zip(c,c[1:])]
    return A,B
def positive(F,tag='',stages=60):
    T,d=array(F)
    path=[]
    def go(T):
        if min(T)>=0:return 1
        need(len(path)<stages and T[0]>=0 and T[-1]>=0,tag,d,''.join(path))
        i=len(path)%len(d)
        s=0
        for j,t in enumerate(half(T,d,i)):
            path.append(str(j));s+=go(t);path.pop()
        return s
    v=go(T)
    print(tag,d,'boxes',v,flush=True)
    return v
