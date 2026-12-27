"""Exact identities for Killing fields of the circular comparison metric."""
from ring_metric import s, x, y, l, n, f, base, G
from sympy import factor, cancel


def ring_test():
    D = factor((1-f)*base)
    assert cancel(D-4*l*(1-n*x*y)/((1-n)*(x-y))) == 0
    # Gaussian curvature of D (dx^2/G(x)-dy^2/G(y)).
    u = s.log(D)
    K = factor(-(G(x)*u.diff(x,2)+G(x).diff(x)*u.diff(x)/2
                 -G(y)*u.diff(y,2)-G(y).diff(y)*u.diff(y)/2)/(2*D))
    assert cancel(K+(1-n**2)*(x-y)**2*(l*(1+n*x*y)+2*n*(x+y))/
                  (16*l*(1-n*x*y)**3)) == 0
    Z = (G(x)*K.diff(x)**2-G(y)*K.diff(y)**2)/D
    # The restriction y=0 probes a rational identity only.
    J = factor((K.diff(x)*Z.diff(y)-K.diff(y)*Z.diff(x)).subs(y,0))
    poly = s.Poly(cancel(J * 2048*l**4/(x**5*(1-n)**4*(1+n)**3)),x)
    assert poly.degree() == 5
    assert cancel(poly.nth(0)-2*l*(l**2*(1-7*n)+8*n**2)) == 0
    assert cancel(poly.nth(5)-3*n**3*(n-1)*(l**2-24*n)) == 0
    assert cancel(cancel(poly.nth(0)/(2*l)).subs(l**2,24*n)-
                  8*n*(3-20*n)) == 0
    special = s.Rational(3,20)
    assert (1+special)**2 < 24*special
    print("Gaussian curvature",K)
    print("Jacobian coefficients",*[factor(poly.nth(j)) for j in (0,5)])


def mp_test():
    m,a,b,z,r = s.symbols("m a b z r")
    A,B = r+a**2,r+b**2
    sigma = A*(1-z)+B*z
    metric = s.diag(A*z,B*(1-z))
    v = s.Matrix([a*z,b*(1-z)])
    w = m/sigma
    block = (w*(metric+w*v*v.T)-(w*v)*(w*v).T).applyfunc(factor)
    assert block[0,1] == block[1,0] == 0
    for i,weight in enumerate((z**2,-(1-z)**2)):
        actual = block[i,i].diff(r)
        assert cancel(actual-m*(b**2-a**2)*weight/sigma**2) == 0
    assert (block.subs(b,a)-m*s.diag(z,1-z)).applyfunc(cancel)==s.zeros(2)
    print("MP circular angular metric",block)


if __name__=="__main__":
    ring_test()
    mp_test()
