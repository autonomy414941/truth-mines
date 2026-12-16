"""Exact elimination and a nondegenerate central model for the moving fold."""
import sympy as s

def need(ok):
    if not ok:
        raise RuntimeError("moving-fold invariant failed")


t,u,K,g,a,b,c=s.symbols("t u K g a b c", positive=True)
F1=-b-c/(1+t)**2
F2=a-c/t**2
F3=a/(1+t)**2+b/t**2
A=s.cancel(((F3-F2)/t-(F2-F1))/(1+t))
B=s.cancel((F2-F1)/(2*A)-s.Rational(1,2))
V=s.cancel(F1-A*B**2)
Y=[u*B,u*(B+1),u*(B+1+t)]
for i,f in enumerate((F1,F2,F3)):
    # Multiplication by u squared, then K u^4 = A and g u^2 = V.
    p=s.cancel(A*(Y[i]/u)**2+V-f)
    need(p==0)


def pole(expr, power):
    return s.cancel(t**power*expr).subs(t,0)


need(s.cancel(pole(A,3)-(b+c))==0)
need(s.cancel(pole(B,0)+s.Rational(1,2))==0)
need(s.cancel(pole(V,3)+(b+c)/4)==0)
need(s.cancel(t**3*g*g*(t**3*A)/K).subs(t,0)==0)
need(s.cancel(pole(V,3)**2-(b+c)**2/16)==0)
one=s.cancel(A.subs({a:1,b:0,c:0}))
need(s.cancel(one+(t*t+3*t+3)/(1+t)**3)==0)

# All-positive model and nonzero derivative of its remaining force equation.
eq={a:s.Rational(1,3),b:s.Rational(1,3),c:s.Rational(1,3)}
t0=s.Rational(1,4)
Ae=s.cancel(A.subs(eq))
Ve=s.cancel(V.subs(eq))
At,Aforce=Ae.subs(t,t0),Ve.subs(t,t0)
Dt=s.cancel((2*Ae*s.diff(Ve,t)-Ve*s.diff(Ae,t)).subs(t,t0))
need(At>0 and Aforce<0 and Dt!=0)
print("Exact nondegenerate three-light model:",At,Aforce,Dt)
print("Quadratic-force elimination and the physical pole exclusions verified")
