"""Rational horizon screen determinants at the same four parameter choices."""
from ring_metric import s, x, y, l, n, g as ring, H
from infinitesimal_test import spherical, Q, Matrix, simplify, cancel


def twist_potentials():
    S=s.sqrt((1+n)**2-l**2)
    p=2*S*l*(1+x)*(1+l-n+2*n*y*(1-x)+n*(1-l-n)*x*y**2)/((1+n-l)*H(x,y))
    r=2*S*l*s.sqrt(n)*x*(y*y-1)/H(x,y)
    # omega_(a,x) = -d_x potential_a
    return Matrix([-r,p])


def samples():
    yield ('MP',spherical(),-10/(y+4-3*x)*Matrix([x,2*(1-x)]),{x:Q(1,2),y:4})
    for name,lam,nu,r in [('ER',Q(1,2),0,-2),('PS',Q(13,18),Q(1,9),-2),
                          ('PSext',Q(2,3),Q(1,9),-3)]:
        yield name,ring,twist_potentials(),{x:0,y:r,l:lam,n:nu}


def horizon_det(g,primitive,point):
    def at(v):
        return cancel(v.subs(point,simultaneous=True))
    f=-at(g[0,0])
    base=at(g[1,1])
    beta=g[3:,0].applyfunc(at)
    h=g[3:,3:].applyfunc(at)
    J=g[3:,3:].diff(x).applyfunc(at)
    twist=-primitive.diff(x).applyfunc(at)
    X=simplify(h.inv()*beta)
    assert cancel(f+beta.dot(X))==cancel(twist.dot(X))==0
    lift=simplify(s.eye(2)+2/(1+f*f)*X*beta.T)
    gram=simplify(lift.T*J*h.inv()*J*lift/(4*base))
    perp=Matrix([twist[1],-twist[0]])
    d0=cancel(gram.det()/4)
    d2=cancel(perp.dot(gram*perp)/base)
    assert d0.is_Rational and d0>=0 and d2.is_Rational and d2>0
    return d0,d2


if __name__=='__main__':
    for name,g,primitive,p in samples():
        d0,d2=horizon_det(g,primitive,p)
        assert (d0==0)==(name=='PSext')
        print(name,d0,d2,[(d0+d2*c**2).evalf(10)**2 for c in (0,Q(1,4))],flush=True)
