"""Exact horizon screen calculations for the full Lorentzian spin connection.

Order psi, phi for the black rings. Use k=1 and write the outer and inner
roots as y=-1/a, -1/b, where 0 <= b <= a < 1 and a>0. Only a is inverted.
"""
from ring_metric import s, x, y, l, n, f, h, H, beta
from sympy import factor, cancel, Matrix


def ring_identities():
    a,b=s.symbols('a b',positive=True)
    # Keep b=0 by direct substitution in all rational identities.
    sub={y:-1/a,l:a+b,n:a*b}
    A=h.subs(sub,simultaneous=True).applyfunc(factor)
    slope=A.diff(x).subs(x,0).applyfunc(factor)
    dx=factor(slope.det())
    target=16*(1+a)**2*(a-b)*(a+b)**4/(a*(1+a*a)**2*(1-b)**2*(1-a*b))
    assert cancel(dx-target)==0
    print('ring det dH at zero',dx,flush=True)
    assert cancel(dx.subs(b,0)-16*a**4*(1+a)**2/(1+a*a)**2)==0
    # The extremal screen splits into a local product.
    E=A.subs(b,a).applyfunc(factor)
    P=E[1,1]
    R=(1+4*a+a*a)/(2*a)
    Q=4*(1+a)**2/(1-a)**2
    den=(1+a*a)*(1+x*x)+4*a*x
    assert cancel(P-8*a*a*(1-x*x)/((1-a*a)*den))==0
    assert cancel(E[0,1]-R*P)==0
    assert cancel(E[0,0]-R**2*P-Q)==0
    assert cancel(P.diff(x).subs(x,0)+32*a**3/((1-a*a)*(1+a*a)**2))==0
    # Physical twist dp wedge dphi - dr wedge dpsi. S=1-a^2 at extremality.
    S=1-a*a
    p=2*S*l*(1+x)*(1+l-n+2*n*y*(1-x)+n*(1-l-n)*x*y**2)/((1+n-l)*H(x,y))
    r=2*S*l*a*x*(y*y-1)/H(x,y)
    ext={l:2*a,n:a*a,y:-1/a}
    U,V=[factor(t.subs(ext,simultaneous=True)) for t in (p,r)]
    W=factor(V.diff(x)+R*U.diff(x))
    assert cancel(W-8*S*(a+1)**2*(1-x*x)/den**2)==0
    # Horizon tangential shifts obey beta=H X and f+beta^T X=0.
    betaH=beta.subs(ext,simultaneous=True).subs(s.sqrt((1+a*a)**2-4*a*a),S)
    W0=Matrix([1,-R])
    leg=factor((W0.T*betaH)[0])
    assert cancel(leg.diff(x))==0
    chi=factor(betaH[1]/P)
    Xi=Matrix([factor(leg/Q),factor(chi-R*leg/Q)])
    assert cancel(leg+2*(a+1)/(1-a))==0 and cancel(chi+(1-a*a)/(2*a))==0
    assert (E*Xi-betaH).applyfunc(cancel)==s.zeros(2,1)
    tang=Matrix([V.diff(x),-U.diff(x)])
    assert cancel(tang.dot(Xi))==0
    assert cancel((f.subs(ext,simultaneous=True)+betaH.dot(Xi)))==0
    print('extreme shift and twist along the parallel screen direction',Xi,W,flush=True)


def mp_identities():
    A,B,z,m,a,b=s.symbols('A B z m a b',positive=True)
    sigma=A*(1-z)+B*z
    row=Matrix([a*z,b*(1-z)])
    D=(s.diag(A*z,B*(1-z))+m/sigma*row*row.T).diff(z)
    assert cancel(D[0,0]-(A+m*a*a*z*(A+sigma)/sigma**2))==0
    assert cancel(D[1,1]+(B+m*b*b*(1-z)*(B+sigma)/sigma**2))==0
    print('MP diagonal derivatives have opposite strict signs')


if __name__=='__main__':
    mp_identities()
    ring_identities()
