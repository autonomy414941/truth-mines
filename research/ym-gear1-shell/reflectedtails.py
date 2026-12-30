"""Small finite fixtures for the anti-increment and Gaussian tail proof.
The proof uses operator inequalities and has no floating point assumptions.
The first fixture is exact. The second evaluates a finite Fourier sum."""
from fractions import Fraction as Q
from itertools import product
from math import exp, cos, sin, isclose
def need(test):
    if not test: raise ArithmeticError
def conj(x):
    return (x[0],-x[1],-x[2],-x[3])
def mul(x,y):
    a,b,c,d=x
    A,B,C,D=y
    return (a*A-b*B-c*C-d*D,a*B+b*A+c*D-d*C,a*C-b*D+c*A+d*B,a*D+b*C-c*B+d*A)
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def imag(x):return (0,)+x[1:]
def rot(x,y):return mul(mul(x,y),conj(x))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def fixture():
    unit=(1,0,0,0);zero=(0,0,0,0)
    X=unit
    Y=unit
    U=zero
    V=zero
    E=zero
    for i in range(1,22):
        t=(i+1,-2,i-7)
        d=sum(k*k for k in t)
        x=(Q(1-d,1+d),)+tuple(Q(2*k,1+d)for k in t)
        y=(Q(4-d,4+d),)+tuple(Q(4*k,4+d)for k in t[::-1])
        need(dot(x,x)==dot(y,y)==1)
        a=mul((0,Q(1,i),Q(-1,i+1),2),x)
        need(dot(a,x)==0)
        def local(x,y,a):return imag(mul(sub(sub(y,x),a),conj(x)))
        z=local(x,y,a)
        need(local(conj(x),conj(y),conj(a))==neg(rot(conj(x),z)))
        inc=mul(sub(y,x),conj(x))
        need(inc[0]==-dot(sub(y,x),sub(y,x))*Q(1,2))
        E=add(E,rot(X,z))
        U=add(mul(U,x),mul(X,a))
        V=add(V,rot(X,inc))
        X=mul(X,x)
        Y=mul(Y,y)
        need(E==imag(sub(V,mul(U,conj(X)))))
        need(dot(X,U)==0)
    # The other reflection rule. Two endpoint connectors act orthogonally.
    z=sub(mul(mul(x,X),conj(y)),Y)
    back=sub(mul(mul(conj(x),Y),y),X)
    need(back==neg(mul(mul(conj(x),z),y)))
    print("21 noncommuting transported derivatives, both reflection rules")
def fourier():
    # B is a nonnegative Gram matrix. h is a real odd trigonometric polynomial.
    # The pair is not a product measure. The weights include both signs.
    x=[(-1.,.3),(.1,.8),(.33,.2),(.2,-.7),(.2,.3)]
    a=[(.3,.8),(-.4,.6),(-.2,-.8),(.9,0.),(-.6,.1)]
    B=[(1,1),(1,3),(2,0),(3,1),(0,4)]
    need(all(dot(v,v)<=1 for v in a))
    b=4.0
    sig2=2/b
    h=[1.,-.8,.2,.3]
    # Direct integrated kernel versus the noise covariance evaluation
    S=0j
    C=0.
    for i,j in product(range(len(x)),repeat=2):
        r=sub(x[j],x[i])
        u=dot(a[i],r)
        v=dot(a[j],r)
        K=exp(-b*dot(r,r)/2)*dot(B[i],B[j])
        cov=dot(a[i],a[j])/b
        for t,p in enumerate(h,1):
            for s,q in enumerate(h,1):
                norm=K*p*q*exp(-sig2*(t*t+s*s)/2)
                C+=norm*(cos(t*u-s*v)*exp(-cov*t*s)-cos(t*u+s*v)*exp(cov*t*s))/2
                for d,e in product((-1,1),repeat=2):
                    angle=d*t*u+e*s*v
                    S+=norm*d*e*(cos(angle)+1j*sin(angle))*exp(d*e*t*s*cov)/4
    need(abs(S.imag)<1.e-12 and S.real>0 and isclose(S.real,-C,rel_tol=1.e-12))
    print("PSD odd Fourier test",round(S.real,10),round(C,10))
def tilted():
    # A tilted stochastic matrix with both a rotation and a cycle current.
    # Auxiliary sphere replaced by the four coordinate directions in 2D.
    # Verify the trace identity under enumeration and opposite tilts.
    T=[[Q(4,6),Q(1,6),Q(1,6)],[Q(1,6),Q(3,6),Q(2,6)],[Q(1,6),Q(2,6),Q(3,6)]]
    e=[(1,0),(0,1),(-1,0),(0,-1)]
    R={}
    z={}
    for i,j in product(range(3),repeat=2):
        if i==j:R[i,j]=0;z[i,j]=(0,0)
        elif i<j:
            k=1+(i+j)%3
            R[i,j]=k;R[j,i]=-k
            z[i,j]=e[i]
            z[j,i]=neg(e[(i-k)%4])
    def mm(A,B):return [[dot(x,y) for y in zip(*B)]for x in A]
    def mat(k):
        A=[[0.]*12 for j in range(12)]
        for i,j,r in product(range(3),range(3),range(4)):
            A[4*i+r][4*j+(r-R[i,j])%4]=float(T[i][j])*exp(k*dot(e[r],z[i,j]))
        return A
    t=.41
    A=mat(t)
    need([list(row) for row in zip(*A)]==mat(-t))
    C=mm(mm(A,A),A);P=mm(mm(T,T),T)
    expected=sum(P[i][j]*C[4*j+u][4*i+v] for i,j,u,v in product(range(3),range(3),range(4),range(4)))/4
    direct=0.
    for i,j,k,l in product(range(3),repeat=4):
        for v in range(4):
            r=v
            y=0
            for p,q in [(i,j),(j,k),(k,l)]:
                y+=dot(e[r],z[p,q])
                r=(r-R[p,q])%4
            direct+=float(P[l][i]*T[i][j]*T[j][k]*T[k][l])*exp(t*y)/4
    need(isclose(expected,direct,rel_tol=1.e-13))
    need(expected<=exp(1)*4*exp(3*t*t/2)*sum(P[i][i]for i in range(3)))
    print("tilted partial arc",round(direct,10))
if __name__=="__main__":
    fixture()
    fourier()
    tilted()
