"""Exact algebra checks for axial.tex. No numerical or analytic assertions here."""
import sympy as s
from math import factorial
from random import Random

def z(e):
    assert s.cancel(s.expand(e)) == 0

def check_radial():
    t,x=s.symbols('t x', positive=True)
    d=s.symbols('d')
    prev=0
    for n in range(0,17):
        c=[s.binomial(n+j,2*j)*s.factorial(2*j)/(2**j*s.factorial(j)) for j in range(n+1)]
        q=sum(c[j]*t**(n-j)*x**(-j) for j in range(n+1))
        z(s.diff(q,x,2)-2*t*s.diff(q,x)-n*(n+1)*q/x**2)
        if n:
            z(q-(n/x+t)*prev+s.diff(prev,x))
        prev=q
        for shift in (0,1):
            p=sum(c[j]*s.prod(d-k for k in range(j+shift,n+1)) for j in range(n+1))
            m=n+1-shift
            z(p-s.prod(d+m-1-2*k for k in range(m)))
        if n<2:
            continue
        a=c[-1]
        E=s.exp(-t*x)*q
        maxj=(n+1)//2
        T=s.series(E,t,0,2*maxj+2).removeO().expand()
        for j in range(maxj+1):
            z(T.coeff(t,2*j+1))
            z(T.coeff(t,2*j)-a*x**(2*j-n))
            a=a/(2*(j+1)*(2*j+1-2*n))
    print('17 centrifugal equations, 16 recurrences, 34 polynomials and static expansions passed')

def gravitational():
    M,r,t,v=s.symbols('M r t v', positive=True)
    f=1-2*M/r
    F=s.Function("Psi")(t,r)
    a=-f*s.diff(r*F,r)/4
    b=-r*s.diff(F,t)/(4*f)
    W=f*(6/r**2-6*M/r**3)
    H=lambda g: -f*s.diff(f*s.diff(g,r),r)+W*g
    z(H(r**3))
    z(s.diff(-a/f,t)+s.diff(f*b,r))
    psi=r*(s.diff(b,t)-s.diff(a,r)+2*a/r)
    z((psi-F).subs(s.diff(F,t,2),-H(F)))
    z(s.diff(r*F,r)+4*a/f)
    z(s.diff(r*F,t)+4*f*b)
    for sign in [-1,1]:
        S=(a+sign*b).subs(M,0)
        DT=(s.diff(S,t)+sign*s.diff(S,r)).subs(s.diff(F,t,2),-H(F).subs(M,0))
        D=lambda u:r*s.diff(u,r)
        z(2*r*DT+D(r*s.diff(F,t))+sign*(D(D(F))-3*F))
    G=s.Function('Y')(v,r)
    av=-(f*s.diff(r*G,r)+r*s.diff(G,v))/4
    br=-r*s.diff(G,v)/(4*f)
    z(br-av/f-s.diff(r*G,r)/4)
    theta=s.symbols('theta')
    X=s.sin(theta)**2*s.cos(theta)
    S=(s.diff(X,theta)-2*s.cos(theta)/s.sin(theta)*X)/2
    assert s.trigsimp(S+s.sin(theta)**3/2)==0
    h=-r*s.Function('F')(v).diff(v)/4
    shear=(h/(2*r*r)).subs(r,2*M)
    alpha=(1/(4*M))*shear-s.diff(shear,v)
    z(alpha-(4*M*s.Function('F')(v).diff(v,2)-s.Function('F')(v).diff(v))/(64*M**2))
    print('static RW, reconstruction, ingoing chart, both signs and horizon normalization passed')

def channels():
    d,u,w,t,nu,r=s.symbols('D U W t nu r')
    c=(d*d-1)*w+d*(d*d-4)*u
    fp=((d*d-3)*u+d*w)/8
    fm=(-(d*d-3)*u+d*w)/8
    z((d*d-3)*d*c-4*((2*d**4-8*d*d+3)*fp+3*fm))
    assert s.expand((d*d-3)*d*c-4*((2*d**4-8*d*d+3)*fm+3*fp))!=0
    z(c.subs({d:s.I*nu,u:1,w:-s.I*nu*(nu**2+4)/(nu**2+1)}))
    F=s.Function('f')(r)
    v=-F/(2*r)
    tensor=-(r*s.diff(F,r)+F)/4
    z(s.diff(v,r)+2*v/r-2*tensor/r**2)
    matrix=s.zeros(9)
    for j in range(9):
        f=t**(j+4)/factorial(j+4)
        q=s.diff(f,t,3)-4*s.diff(f,t)
        for k in range(9):
            matrix[k,j]=s.diff(3*q-s.diff(q,t),t,k).subs(t,0)
    z(matrix.det()+1)
    print('two channels with sign-swap rejection, phase kernel, momentum seed and rank-nine jet map passed')

def kernel():
    x=s.symbols('x0:3',positive=True)
    r2=sum(e**2 for e in x)
    c=s.Function('k')(*x)
    for i in range(3):
        for j in range(3):
            D=c*x[i]*x[j]/r2**s.Rational(3,2)
            for k in range(3):
                V=c*(x[i]*int(j==k)+x[j]*int(i==k))/r2**s.Rational(3,2)-s.diff(D,x[k])
                z(V-x[i]*x[j]*(3*x[k]*c/r2-s.diff(c,x[k]))/r2**s.Rational(3,2))
    print('27 support-kernel identities passed')

def boost():
    rng=Random(506)
    eta=s.diag(-1,1,1,1)
    for _ in range(36):
        p=s.Matrix([s.Rational(rng.randint(-10,10),20) for i in range(3)])
        c=(1+p.dot(p))/(1-p.dot(p))
        y=2*p/(1-p.dot(p))
        T=s.eye(4)
        T[0,0]=c
        T[0,1:]=y.T
        T[1:,0]=y
        T[1:,1:]=s.eye(3)+y*y.T/(1+c)
        assert T.T*eta*T==eta and T.det()==1
        v=s.Matrix([0]+[rng.randint(-9,9) for i in range(3)])
        q=T*v
        assert q[1:,0].dot(q[1:,0])>=v.dot(v)
        assert c**2*q[0]**2 <= (c**2-1)*q[1:,0].dot(q[1:,0])
    print('36 rational boosts and compact tilt inequalities passed')

if __name__=="__main__":
    check_radial()
    gravitational()
    channels()
    kernel()
    boost()
