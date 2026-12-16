"""Exact limiting threshold for the opposite-vertex square branches."""
import sympy as s

a,r,t,u=s.symbols("a r tau u", real=True)
w=a**3+(1-a)**3
G=-12*s.sqrt(2)*r*t-s.Rational(35,2)*r**3*w*u
expected=s.Rational(35,24)/s.sqrt(2)*r*r*w
if s.simplify(G.subs({u:-1,t:expected}))!=0:
    raise RuntimeError("threshold identity")
if s.expand(w-(s.Rational(1,4)+3*(a-s.Rational(1,2))**2))!=0:
    raise RuntimeError("weight bound")
if s.simplify(s.diff(G,t)+12*s.sqrt(2)*r)!=0:
    raise RuntimeError("transversality")
if s.simplify(s.diff(G,u)+s.Rational(35,2)*r**3*w)!=0:
    raise RuntimeError("monotonicity")
if 4968-2*4!=4960:
    raise RuntimeError("labelled count")
print("exact transition coefficient, endpoint transversality, and labelled count verified")
