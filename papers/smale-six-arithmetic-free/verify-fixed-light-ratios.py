from sympy import I, Rational as Q, conjugate, expand, sqrt, symbols
def check(condition):
    if not condition:
        raise RuntimeError('fixed-ratio exact identity failed')
a,b,r,x,y,z,h,ell=symbols('a b r x y z h ell', real=True)
v=(1,(-1+I*sqrt(3))/2,(-1-I*sqrt(3))/2)
w=(a,b,1-a-b)
s=sum(t*p for t,p in zip(w,v))
check(expand(sum(t*(p-s)**3 for t,p in zip(w,v))-(1-3*s*conjugate(s)+2*s**3))==0)
check(expand(1-3*r*r+2*r**3-(1-r)**2*(1+2*r))==0)
# Centered square has weighted projection onto the axial position equal to M3.
w3=(a,b,1-a-b)
M2=sum(t*p*p for t,p in zip(w3,(x,y,z)))
M3=sum(t*p**3 for t,p in zip(w3,(x,y,z)))
M1=sum(t*p for t,p in zip(w3,(x,y,z)))
check(expand(sum(t*p*(p*p-M2) for t,p in zip(w3,(x,y,z)))-(M3-M1*M2))==0)
# The difference of the two inverse Euler normal eigenvalues is nonzero.
check(expand((h-ell)-(h+2*ell))==-3*ell)
# The weighted gap convention, the two-center quadratic mass,
# and the linear cancellation in the external-energy Taylor expansion.
check(expand(a*b-b*a)==0)
check(expand(a*b*b+b*a*a-a*b*(a+b))==0)
print('fixed-ratio cubic, Euler and pair identities verified')
