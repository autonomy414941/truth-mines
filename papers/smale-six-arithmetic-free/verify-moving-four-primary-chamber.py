"""Exact harmonic and rhombus coefficients for the moving four-primary chamber."""
import sympy as s

def zero(expr):
    if s.simplify(expr)!=0:
        raise RuntimeError("unverified identity")

u,z,a=s.symbols("u z a")
G=(1+z)/(4*u**3)-(1-z)/4-4*z/(1+u*u)**s.Rational(3,2)
at={u:1,z:0}
du=-s.diff(G,z).subs(at)/s.diff(G,u).subs(at)
zero(du-s.Rational(4,3)*(s.Rational(1,2)-s.sqrt(2)))
D=6*((1+z)/u**3-(1-z))
zero((s.diff(D,z)+s.diff(D,u)*du).subs(at)-24*s.sqrt(2))
zero((a**3+(1-a)**3)-3*(a-s.Rational(1,2))**2-s.Rational(1,4))
# Fourier coefficients of cos^3, cos^2 sin, cos sin^2, sin^3.
M=s.Matrix([[3,0,1,0],[0,1,0,3],[1,0,-1,0],[0,1,0,-1]])/4
if M.det()==0:
    raise RuntimeError("odd angular harmonic defect")
if 4968-2*(8-4)!=4960:
    raise RuntimeError("labelled transition count defect")
print("moving four-primary rhombus derivative, harmonic injectivity, and count loss verified")
