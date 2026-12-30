"""CHT (3.1)-(3.4). Exact ergosurface and axial factors in the angular metric."""
from sympy import ring, ZZ

_, x, y, a, b, t = ring("x,y,a,b,t", ZZ)
d = 1-a*b
f = 1-t*a-t*b+a*b
g = a-t*b+a*b-t*a*a
e = a+t*b-a*b-t*a*a
L = a+b
S = (t-a)*(1-t*a)
W = g+b*(t-a)*(1+b)


def G(x):
    return (1-x*x)*(1+a*x)*(1+b*x)


def H(x, y):
    return (f*g+b*(t-a)*(1+t)*f+b*g*e*x*x*y*y+b*L*S*(1-t*a*x*x*y*y)
            + t*L*(1-t*a-b*(t-a)*x*y)*((1-t*a)*x+b*(t-a)*y))


def F(x, y):
    return (G(x)*(y*y-1)*(a*(1-t*t)*W**2
            - L*(1-t*a)*(1+b*y)*(g*e-t*a*(t-a)*W))
            + b*G(y)*(S*(t*L**2*(1-t*a)+W*(L-a*b*x)*x)
            + (g*e+t*a*f*(f-1)*(f-g+e))*(1+L*x)*x**2
            + a*b*f*(g*e-t*a*L*S)*x**4))


P = (1+y)*(f*(1+b*x*x*y)+b*(1-a)*(1+t*x-x*y*(x+t)))
Q = (1-x*x)*y
J = (1-x*x)*(1-y*y)*(f*g+b*(t-a)*(1+t)*f-b*g*e*x*y+b*L*S*(1+t*x+t*y+t*a*x*y))
M = L**2*t*f**2*e*a*b*(x-y)**2
# Clear the common denominators and suppress the following constant factors
# in the three entries: -2, +2, -2 L sqrt(b S), respectively.
psi = (F(x, y)*(1-t)*g*H(x, y)+M*S*(1+t)*P**2)
phi = (F(y, x)*H(x, y)-M*b*(1-t*t)*g*Q**2)
mix = (J*H(x, y)+L*t*(1+t)*f**2*e*P*Q*(x-y))
for v, divisor in [(psi, 1+y), (phi, 1-x*x), (mix, (1+y)*(1-x*x))]:
    quotient = v.exquo(H(y, x)*divisor)
    if not quotient or quotient*H(y, x)*divisor != v:
        raise AssertionError('angular numerator')
    print(len(v), 'terms before division,', len(quotient), 'after')
