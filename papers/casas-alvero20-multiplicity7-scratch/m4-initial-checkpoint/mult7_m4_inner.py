import sympy as s
a,b,c,d,x=s.symbols('a b c d x')
q3=-11*d;q2=15*c*d+2*c*c;q1=-9*q2*b+d*b*b+6*b**3
H=7*q1+16*q2*a+5*q3*a*a+6*a**3
P=x**4+q3*x**3+q2*x*x+q1*x
Q=P-P.subs(x,a)
eq=[H]+[r*Q.subs(x,r) for r in (b,c,d)]
for i,z in enumerate((a,b,c,d)):
 sub={v:0 for v in (a,b,c,d)[:i]};sub[z]=1
 rem=(a,b,c,d)[i+1:]
 F=[f.subs(sub) for f in eq]
 if not rem:print(i,F,flush=True);continue
 G=s.groebner(F,*rem,modulus=19,order='grevlex')
 print(i,list(G),flush=True)
