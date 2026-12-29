"""Polynomial equality family and rational checks for the three-cube area estimate.
Standard library. No optimization or floating point in the tests."""
from fractions import Fraction as Q
from itertools import product, permutations
from random import Random
def need(a):
    if not a:raise ArithmeticError
def add(*vs):return tuple(map(sum,zip(*vs)))
def scale(t,x):return tuple(t*v for v in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sq(v):return dot(v,v)
def inv(a):return a[:1]+scale(-1,a[1:])
def mul(a,b):
    w,x,y,z=a;q,p,u,v=b
    return w*q-x*p-y*u-z*v,w*p+x*q+y*v-z*u,w*u+y*q+z*p-x*v,w*v+z*q+x*u-y*p
def rot(a,b):return mul(mul(a,(0,*b)),inv(a))[1:]
def flip(x,i):return x[:i]+(-x[i],)+x[i+1:]
def face(E,x,i,j):
    def p(i,j):return mul(E[x,i],E[flip(x,i),j])
    return mul(p(i,j),inv(p(j,i)))
def equality():
    t={}
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        a=tuple(int(j==i)for j in range(3))
        t[i,3]=t[j,k]=a;t[3,i]=t[k,j]=scale(-1,a)
    V=list(product([-1,1],repeat=4))
    # Clear denominators. The two polynomials below have degrees <=4 and <=8.
    for w in range(2,11):
        E={(x,i):(w,*add(*(scale(x[i]*x[j],t[j,i])for j in range(4)if i!=j)))
                    for x in V for i in range(4)}
        D=w*w+3
        for (x,i),a in E.items():
            need(sq(a)==D and E[flip(x,i),i]==inv(a))
            P=[face(E,x,i,j) for j in range(4)if i!=j]
            for b,c in permutations(P,2):
                need(b[0]==D**2-8*(w-1)**2)
                need(-dot(b[1:],c[1:])==32*(w-1)**3*(w+1)**2)
    print("degree checks on all four-cube corners passed")
def randomcube(seed,d):
    rng=Random(seed)
    V=list(product([-1,1],repeat=3))
    E={}
    for x in V:
        for i in range(3):
            if x[i]<0:continue
            v=tuple(rng.randint(-3,3)for j in range(3))
            r=sq(v);q=scale(Q(1,d*d+r),(d*d-r,*scale(2*d,v)))
            need(sq(q)==1)
            E[x,i]=q;E[flip(x,i),i]=inv(q)
    order=[(0,1,2),(1,0,2),(1,2,0),(2,1,0),(2,0,1),(0,2,1)]
    def U(x,i,j,k):return mul(E[x,i],mul(E[flip(x,i),j],E[flip(flip(x,i),j),k]))
    def avg(h):return sum(h(x)for x in V)/8
    f={};H={};A={};M={};D={}
    for x in V:
        for i,j,k in order[::2]:
            y=face(E,x,j,k)
            H[x,i]=y[0]
            f[x,i]=scale(-x[0]*x[1]*x[2],y[1:])
    G={(x,i):add(f[x,i],rot(E[x,i],f[flip(x,i),i]))for x in V for i in range(3)}
    F={x:add(*(f[x,i]for i in range(3)))for x in V}
    B={x:add(*(G[x,i]for i in range(3)))for x in V}
    v=avg(lambda x:sum(sq(f[x,i])for i in range(3)))
    c=avg(lambda x:sum(dot(f[x,i],f[x,(i+1)%3])for i in range(3)))/3
    w=avg(lambda x:sq(F[x]))
    r=avg(lambda x:dot(B[x],F[x]))
    O=avg(lambda x:sum(sq(G[x,i])for i in range(3)))
    need(w==v+6*c and 2*r==O+24*c)
    C=6*c/(v+3*c)
    need(avg(lambda x:sum(sq(add(G[x,i],scale(C,f[x,i]),scale(-C,F[x])))
                    for i in range(3)))==O-72*c*c/(v+3*c))
    for x in V:
        z=scale(-1,x)
        M[x]=(sq(F[x])+sq(F[z]))/2
        W=[U(x,*p)for p in order]
        t=add(*(mul(W[i-1],inv(W[i]))[1:]for i in range(6)))
        need(t==scale(-x[0]*x[1]*x[2],B[x]))
        A[x]=sum(1-dot(W[i-2],W[i])for i in range(6))
        D[x]=sum((dot(W[i-2],W[i-1])-dot(W[i-1],W[i]))**2 for i in range(6))/2
        need(A[x]==3*v+12*c-M[x]+D[x] and 3*sq(B[x])<=A[x]**2)
    need(avg(lambda x:M[x])==w)
    if min(H.values())>=Q(1,2):
        k=max((1-h)/(1+h)for h in H.values())
        peak2=1-min(H.values())**2
        need(max(D.values())<=2*k*min(v,3*peak2-v))
        h=Q(8,25)
        if peak2<=4*h*h*(1-h*h):
            need(c*(1-h)<=v*h/3)
    if r>0:
        need(3*r*r<=w*(2*v+6*c+max(D.values()))**2)
    lam=Q(7,16)
    def P(x,i):return scale(Q(1,2),add(B[x],rot(E[x,i],B[flip(x,i)])))
    def N(x,i):return add(B[x],scale(-1,P(x,i)))
    n=avg(lambda x:sum(sq(N(x,i))for i in range(3)))
    b=avg(lambda x:sq(B[x]))
    yp=24*c+avg(lambda x:sum(sq(add(G[x,i],scale(-lam,P(x,i))))for i in range(3)))
    need(yp==2*r-(2*lam-3*lam**2)*b-lam**2*n)
    need((2*r-b)**2<=(4*w-2*r)*n)
def constants():
    m=Q('0.3195');p=Q('0.161886');g=p/(1-p)
    need(4*p*p*(1-p*p)>m*m)
    print(float(4*(1-g)),float(16-32*g))
if __name__=="__main__":
    equality()
    for j in range(40):randomcube(20197+j,[2,23,94,155][j%4])
    print("40 exact off-shell checks passed")
    constants()
