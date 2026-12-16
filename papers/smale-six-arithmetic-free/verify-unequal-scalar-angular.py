from sympy import Rational as Q, diff, expand, symbols
def check(v):
    if not v:
        raise RuntimeError('cubic/quartic angular identity failed')
X,Y,A,B,z=symbols('X Y A B z')
P=A*(Y**3-3*Y*X**2)+B*(Y**2+X**2)*Y
norm=expand(diff(P,X)**2+diff(P,Y)**2)
# On the unit circle z=cos^2(theta). cos(4 theta)=8 z^2-8 z+1.
circle=expand(norm.subs(X**4,(1-z)**2).subs(X**2,1-z).subs(Y**4,z**2).subs(Y**2,z))
check(circle.coeff(z,2)==48*A*B)
# Mode-4 coefficient is 6AB; divide the center correction by -2h.
print('reflection cubic squared-gradient quartic mode checked')
