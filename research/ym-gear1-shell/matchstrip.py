"""Integer certificate for the SU(2) and U(1) losses on the two horizontal lines.
Only the standard library is used."""
from math import comb, factorial, lcm, isqrt
from fractions import Fraction as Q
def need(x):
    if not x:raise ArithmeticError()
import sys
circle=sys.argv[1:]==['--circle']
need(not sys.argv[1:] or circle)
offset=0 if circle else 1
N,J,L,H=192,32,20,24
K=2*J
powers=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6, 8, 9, 11, 12, 14, 16, 19, 21, 24, 27, 30, 34, 38, 42, 46, 51, 56, 61, 67, 73, 79, 86, 93, 100, 108, 117, 126, 135, 145, 155, 166, 177, 189, 201, 214, 228, 242, 256, 272, 288, 304, 322]
def moments(n):
    # Unscaled squared norm of a sum of six independent uniform S^3 or S^1 vectors.
    m=[1]*(n+1)
    c=[]
    for k in range(n+1):
        row=[]
        for a in range(k+1):
            u=(k+1)*comb(k,a)**2 if circle else comb(k+1,a)*comb(k+1,a+1)
            need(u%(k+1)==0)
            row.append(u//(k+1))
        c.append(row)
    for _ in range(5):m=[sum(cc*y for cc,y in zip(t,m))for t in c]
    need(m[1:3]==[6,66 if circle else 51])
    m=[j*36**(n-i)for i,j in enumerate(m)]
    w=[comb(n,i)*sum((-1)**j*q*comb(n-i,j)for j,q in enumerate(m[i:]))for i in range(n+1)]
    need(min(w)>0 and sum(w)==36**n)
    return w
def logb(x,y):
    # positive ratio. Return integer lower and upper bounds at scale T
    need(x>0 and y>0)
    if x<y:
        a,b=logb(y,x);return -b,-a
    n=x.bit_length()-y.bit_length()
    if x<(y<<n):n-=1
    y<<=n
    need(y<=x<2*y)
    def red(a,b):
        z=(a-b)*T//(a+b)
        v=z;s=0
        for i in range(1,41,2):
            s+=v//i
            v=v*z*z//(T*T)
        return 2*s
    v=red(x,y)+n*red(2,1)
    return v,v+1000*(n+1)
T=10**15
def lowlogc(u):
    x=Q(2*u+1,2*L)
    y=sum((x*x/4)**j/(factorial(j)*factorial(j+offset))for j in range(J+1))
    return logb(y.numerator,y.denominator)[0]
def cpow(x,y):
    a=[1];b=[0]
    for _ in range(K):
        v,w=a[-1],b[-1]
        a.append(x*v-y*w);b.append(y*v+x*w)
    return a,b
def build():
    den=[comb(N,j)*comb(K,2*j)*L**(2*j)*factorial(j)*factorial(j+offset)for j in range(J+1)]
    G=lcm(*den)
    A=[[[ (2*j-r,r,9**j*(G//den[j])*comb(l,r)*comb(K-l,2*j-r))
         for r in range(max(0,2*j+l-K),min(2*j,l)+1)]for j in range(J+1)]for l in range(K+1)]
    return G,A
def logcost(u,m,W,G,A):
    a,b=cpow(u,H)
    c,d=cpow(u+1,H)
    x=[u**r for r in range(K+1)]
    y=[(u+1)**r for r in range(K+1)]
    total=0
    unit=10**16;P=10**74
    for row in A:
        X=[sum(q*x[i]*y[j]for i,j,q in s)for s in row]
        Y=[sum(q*(a[i]*c[j]-b[i]*d[j])for i,j,q in s)for s in row]
        Z=[sum(q*(a[i]*d[j]+b[i]*c[j])for i,j,q in s)for s in row]
        for w in W:
            # X[0],Y[0],Z[0] equal G times the exact Bernstein coefficients.
            z=X[0]*unit//G
            need(z>=unit)
            ar=abs(Y[0])*unit//G+1
            ai=abs(Z[0])*unit//G+1
            mag=isqrt(ar*ar+ai*ai)+1+unit//(10**8 if circle else 10**10)
            # Upper bound on (mag^2/z^2)^m in units of P
            h=(mag*mag*P)//(z*z)+1
            v=P;r=m
            while r:
                if r%2:v=(v*h)//P+1
                h=(h*h)//P+1
                r//=2
            total+=w*v*z**6
            for i in range(J):
                X[i]+=X[i+1];Y[i]+=Y[i+1];Z[i]+=Z[i+1]
    return logb(total,(K+1)*36**N*P*unit**6)[1]
def verify():
    need(len(powers)==3*L and min(powers)>=3)
    need(9*(9*L**2+H**2)<94*L**2)
    need(10*94<(J+2)*(J+2+offset) and 10*94**(J+1)*(10**8 if circle else 10**10)<9*factorial(J+1)*factorial(J+1+offset))
    need(3**41>10**18)
    need(comb(5,2)*2**3//4>2**4)
    mate={}
    for a,b in [(0,1),(2,6),(3,11),(4,12),(5,7),(8,10),(9,13),(14,15)]:
        need((a^b) in (1,2,4,8))
        mate[a]=b;mate[b]=a
    for x in range(16):
        for i in range(4):
            for j in range(i):
                y,z=x^(1<<i),x^(1<<j)
                need(sum([mate[x]==y,mate[x]==z,mate[y]==z^(1<<i),mate[z]==y^(1<<j)])==1)
    W=moments(N)
    G,A=build()
    s=0
    for u,m in enumerate(powers):
        t=36*lowlogc(u)-logcost(u,m,W,G,A)
        s+=max(0,t//(2*m*L))
        if (u+1)%10==0:print('through',Q(u+1,L),'lower',s,'/',T,flush=True)
    h=Q(H,L)
    R=Q('.549') if circle else Q('.644')
    need(Q(s,T)>(Q('.230') if circle else Q('.829')))
    need(6*h*h-2*Q(s,T)<4*Q('3.14159')*(h-R))
    print('strip passed',R)
if __name__=='__main__':verify()
