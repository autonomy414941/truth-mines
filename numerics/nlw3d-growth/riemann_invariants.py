"""Averaged one-phase flow of w_xy=-w^p: with P=<w^{p+1}>, <w_x^2>=P e^{2t}, <w_y^2>=P e^{-2t}, k=2/(p+1):
   d_y(P e^{2t}) = -k d_x P ,  d_x(P e^{-2t}) = -k d_y P.   Claim: t +- c ln P are Riemann invariants, c = sqrt(1-k^2)/2."""
import sympy as sp
x,y,k=sp.symbols('x y k',positive=True); s=sp.Function('s')(x,y); t=sp.Function('t')(x,y)
P=sp.exp(s); sx,sy,tx,ty=sp.symbols('sx sy tx ty')
e1=sp.diff(P*sp.exp(2*t),y)+k*sp.diff(P,x); e2=sp.diff(P*sp.exp(-2*t),x)+k*sp.diff(P,y)
r={sp.diff(s,x):sx,sp.diff(s,y):sy,sp.diff(t,x):tx,sp.diff(t,y):ty}
sol=sp.solve([sp.simplify((e1/P).subs(r)),sp.simplify((e2/P).subs(r))],[sy,ty],dict=True)[0]
c=sp.sqrt(1-k**2)/2; T=sp.Symbol('T')
for sg in (1,-1):
    Rx=tx+sg*c*sx; Ry=(ty+sg*c*sy).subs(sol)
    speed=sp.simplify((-Ry/Rx).subs(t,T)); indep=sp.simplify(sp.diff(speed,sx)),sp.simplify(sp.diff(speed,tx))
    print("sign",sg,": speed dx/dy =",sp.simplify(speed),"  independent of the gradients:",indep==(0,0))
b=(1/sp.sqrt(1-k**2)-1)/2
for p in (5,7,9): print("p =",p," exponent of the other invariant in ln sqrt<w_x^2>: -",sp.N(b.subs(k,sp.Rational(2,p+1)),6),
    "  exponent of the amplitude ratio:",sp.N((b*((p+1)/sp.Integer(2)+(p+1)*c)).subs(k,sp.Rational(2,p+1)),6))
