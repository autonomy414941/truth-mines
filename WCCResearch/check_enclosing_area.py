"""Exact checks and stress tests for the enclosure and signed-volume arguments.
These are not numerical tests of cosmic censorship.
"""
from fractions import Fraction as F
from math import isqrt, sqrt, pi
from itertools import product
from random import Random
import sympy as sp


def certificate():
    """Rational lower rectangle sum, rounded down at both stages."""
    n, b, q = 1024, 10**6, 10**8
    lower = 0
    for j in range(1, n + 1):
        Dnum = 80*n*n + 49*j*n - 12*j*j
        Dden = 80*n*n
        t = isqrt(b*b*(n*n-j*j))
        lower += q*t*Dden**2 // (b*n*n*Dnum**2)
    assert F(lower,q) > F(542,1000)
    assert 4096*F(22,7)/F(542,1000)**4 < 150000
    print(f"  L >= {lower}/{q}, 4096 pi / L^4 < 150000")
    assert F(49,20)**2 > 6
    assert F(49,20)-F(3,5) > F(11,6)
    return 4


def distortion():
    rng = Random(704261)
    loops = 0
    def test(x,y,z):
        a,b,c=sorted((x,y,z))
        r2=(a-1)**2+(b-1)**2+(c-1)**2
        if r2 >= 1:
            return 0
        r = sqrt(r2)
        D = 1+49*r/80-3*r2/20
        p2=(1-r2)/D**4
        assert p2 <= a*b+2e-15
        assert p2*(b*c)**2 <= a*b+2e-15
        # Over only one of a pair of opposite orientations the same
        # estimate is needed. Test singular values arbitrarily close to zero.
        assert p2*max(1,b*c)**2*c <= a*b*c+4e-15
        return 3
    for j in range(40000):
        a,b,c = [rng.uniform(.00001,1.99999) for _ in range(3)]
        loops += test(a,b,c)
        e = 10**rng.uniform(-15,-1)
        loops += test(e,1+rng.random()*sqrt(e),1+rng.random()*sqrt(e))
    # Non-necessity of too strong a version, without cofactor compensation.
    a,b,c=.90,1.1,1.2
    assert (1-sqrt((a-1)**2+(b-1)**2+(c-1)**2))**2*(b*c)**2 > a*b
    return loops+1


def trace_and_kato():
    # Trace-free Hessian in a frame with first direction v.
    a,b,d,e,f=sp.symbols("a b d e f",real=True)
    H=sp.Matrix([[a,d,e],[d,b,f],[e,f,-a-b]])
    norm = sum(x*x for x in H)
    remainder = 2*norm-3*sum(x*x for x in H[:,0])
    assert sp.expand(remainder-((a+2*b)**2+d*d+e*e+4*f*f)) == 0
    # Tangent graph trace loss and first term of X.
    x,y,z=sp.symbols("x y z",real=True)
    u=sp.Matrix([x,y,z])
    nu2=1+u.dot(u)
    P=sp.eye(3)-u*u.T/nu2
    assert sp.simplify(P.trace()-2-1/nu2)==0
    assert all(sp.simplify(v)==0 for v in (sp.eye(3)+u*u.T)*P-sp.eye(3))
    for j in range(3):
        dlog=sum(sp.diff(sp.log(nu2)/2,t)*H[i,j] for i,t in enumerate(u))
        assert sp.simplify(dlog-(H*u)[j]/nu2)==0
    return 6


def signed_volume():
    # A direct check in a band with sum of radial maps of either sign.
    # One level contribution is an inward sphere, the other two outward.
    t=sp.symbols('t',real=True)
    g=[(4-2*t,-1),(1+t,1),(2+t,1)]
    vol=sum(orient*y**3 for y,orient in g)/3
    jac=sum(orient*y**2*sp.diff(y,t) for y,orient in g)
    assert sp.expand(sp.diff(vol,t)-jac)==0
    assert vol.subs(t,0)<0 and vol.subs(t,1)>0
    count=2
    # Concentric unit images with multiplicity, reversed sheets, and
    # complete cancellation. Cubed isoperimetric inequality after scaling.
    for a,b in product(range(51),repeat=2):
        assert (a+b)**3 >= abs(a-b)**2
        count+=1
    # A fractional sheet of less than one would violate this bound.
    assert F(1,2)**3 < F(1,2)**2
    # Exact 1-D primitive. The 8 counts both tails and the central region.
    x=sp.symbols("x",positive=True)
    assert sp.simplify(2*(1+sp.integrate(x**(-sp.Rational(4,3)),(x,1,sp.oo))))==8
    # Inserting a jump spends strictly less than the variation of the
    # primitive in the absolutely continuous part.
    def primitive(y):
        if y<0:
            return -primitive(-y)
        return y if y<=1 else 4-3/y**(1/3)
    for j in range(1,50):
        pieces=[(-100,-2),(-2,0),(1/j,1/j+1),(60,100)]
        used=sum(primitive(b)-primitive(a) for a,b in pieces)
        assert 0<used<primitive(100)-primitive(-100)<8
        count+=1
    return count+2


def collar():
    d,A,s=sp.symbols("d A s",positive=True)
    w=-A*sp.log(d-s)
    slope=sp.diff(w,s)
    v=A/sp.sqrt(A*A+(d-s)**2)
    assert sp.simplify(v**2-slope**2/(1+slope**2))==0
    assert sp.simplify(sp.diff(v,s)-A*(d-s)/(A*A+(d-s)**2)**sp.Rational(3,2))==0
    # Test weak barriers with non-strict initial expansion, and both signs
    # of tr k by simultaneously reversing the graph.
    count=2
    for n in range(1,100):
        delta=1/n
        ad=delta/1024
        for j,h,k,sign in product(range(-8,8),(-10,0,10),(-20,0,20),(-1,1)):
            # worst permitted H + tr_S k on the collar is +delta/4
            dist=ad*(1-j/8)
            vel=1/sqrt(1+dist**2)
            velp=dist/(1+dist**2)**1.5
            K=sign*(delta/4-h)
            op=sign*(velp+h*vel)+K+(1-vel*vel)*sign*k-sign*(3-vel*vel)*delta
            assert sign*op<=-delta
            count+=1
    # Schwarzschild rest barriers. In the outward proper coordinate at
    # area radius R0=20 and mass one, sqrt(.9) <= R' <= 1.
    for j in range(-160,161):
        ell = 10**(j/10)
        A = 1e5
        slope2=A*A/(4*ell**3)
        assert 2*sqrt(.9)/(20+ell)-1.5/(ell*(1+slope2))>0
        count+=1
    return count


def boost():
    g,v,c,m=sp.symbols('g v c m',real=True,positive=True)
    X=sp.Matrix([sp.sqrt(1-c*c),0,c])
    phi_den=(1+(g*g-1)*c*c)**sp.Rational(3,2)
    grad=-m*sp.diag(1,1,g*g)*X/phi_den
    D=sp.diag(1,1,2*g*g-1)
    boost_dir=sp.Matrix([0,0,2*g*g*v])
    Tphi=-m*v*g*g*c/phi_den
    k=boost_dir*grad.T+grad*boost_dir.T-D*Tphi
    p=(k-sp.eye(3)*k.trace())*X
    energy=((D-sp.eye(3)*D.trace())*grad).dot(X)
    assert sp.simplify(energy*phi_den-2*m*g*g)==0
    assert sp.simplify(p[2]+v*energy)==0
    primitive=c/sp.sqrt(1+(g*g-1)*c*c)
    assert sp.simplify(sp.diff(primitive,c)*phi_den-1)==0
    assert sp.simplify(primitive.subs(c,1)-primitive.subs(c,-1)-2/g)==0
    n=4
    for k in range(1,500):
        m0=F(k,11)
        u=F(k,k+1)
        gamma=(1+u*u)/(1-u*u)
        vel=2*u/(1+u*u)
        E=m0*gamma
        P=-vel*E
        assert E*E-P*P==m0*m0
        assert E+F(1,k)>abs(P)
        n+=2
    return n


if __name__=="__main__":
    total=0
    for f in (certificate,distortion,trace_and_kato,signed_volume,collar,boost):
        count=f()
        total+=count
        print("PASS",f.__name__,count)
    print("PASS",total,"checks")
