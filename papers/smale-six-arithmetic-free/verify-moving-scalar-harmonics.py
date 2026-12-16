"""Exact harmonic identities in the moving-scalar normal profiles."""

import sympy as s


def need(v):
    if not v:
        raise RuntimeError("moving-scalar harmonic invariant failed")


x,y,u,v,c2,s2=s.symbols("x y u v c2 s2",real=True)
Q=s.expand(s.re((u-s.I*v)*(c2+s.I*s2)*(x+s.I*y)))
B=s.Matrix([Q.coeff(c2),Q.coeff(s2)]).jacobian([u,v])
need(B==s.Matrix([[x,y],[-y,x]]))
need(s.expand(B.det()-x*x-y*y)==0)

c,d,L,T=s.symbols("c d L tau",real=True)
w=((1-c-d)/2,(1-c+d)/2,c)
z=(-L/2,L/2,s.I*T*L)
center=sum(a*b for a,b in zip(w,z))
M3=s.expand(sum(a*(b-center)**3 for a,b in zip(w,z)))
at={c:0,d:0}
need(M3.subs(at)==0)
need(s.diff(M3,d).subs(at)==-L**3/4)
need(s.simplify(s.diff(M3,c).subs(at).subs(T**3,3*T/4))==-3*s.I*T*L**3/2)

a,b=s.symbols("a b",real=True)
binary=s.expand(a*(-b*L)**3+b*(a*L)**3)
need(s.expand((binary+a*b*(b-a)*L**3).subs(a,1-b))==0)

w0=s.symbols("w",real=True)
for cos2,bound in [(-s.Rational(1,2),3*(w0-s.Rational(1,2))**2+s.Rational(1,4)),
                   (s.Integer(1),s.Integer(1))]:
    modulus=w0**2+(1-w0)**2+2*w0*(1-w0)*cos2
    need(s.expand(modulus-bound)==0)

Z,A,C=s.symbols("Z A C")
f=A*(Z**3-Z**-3)/(2*s.I)+C*(Z-Z**-1)/(2*s.I)
need(s.expand(f*f).coeff(Z,6)==-A**2/4)
for q in range(1,4):
    T2=Z**2+Z**-2
    need(s.expand(T2**q).coeff(Z,6)==(1 if q==3 else 0))

# The simple-zero argument at a fixed scalar Hessian is not uniform
# in anisotropy: the following admissible leading torque has a triple zero.
theta=s.symbols("theta", real=True)
F=s.sin(3*theta)-s.Rational(3,2)*s.sin(2*theta)
need([s.diff(F,theta,k).subs(theta,0) for k in range(4)]==[0,0,0,-15])
print("Moving scalar harmonics: moments, noncancellation and a triple-zero obstruction verified")
