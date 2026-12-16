"""Exact arithmetic inequalities for the heavy-energy criterion."""
from sympy import symbols, Rational as Q, Poly, cancel, expand, factor
s=symbols('s',positive=True)
b=s**2
# Common setup on 0<s<=1 after scaling/swapping the large masses.
c=s**3/(1+b)**2
M=1+b+c
A=b+(1+b)*c
# The derivative of (b+(1+b)c)/(1+b+c)^(1/3) has positive numerator.
y=symbols('y')
assert expand(3*(1+b)*(1+b+y)-(b+(1+b)*y)) == expand(3+5*b+3*b*b+2*y+2*b*y)
assert cancel((1+b)**3*c**2-b**3/(1+b))==0
# Cubes of partial-energy bounds vs low-energy bound, factored positively.
P=cancel((1+b)**3*(1-c**2)-1)
assert cancel(P-(3*b+3*b**2+b**3-b**3/(1+b)))==0
P=cancel((1+b)**3*(1-(c/b)**2)-b**3)
assert cancel(P-(1+3*b+3*b**2-b/(1+b)))==0
# (1+3 sqrt(3))^2=28+6sqrt(3)<39.
assert Q(11,6)**2>3
f=expand((1+s*s)**3*(1+s+s*s)**3*((1+s*s)**2+s**3)
               -39*s**3*((1+s*s)**3+s**3))
assert cancel(f-s**3*(1+b)**2*(A**3*(1+c)/(c**3)-39*M))==0
rem=Poly(f-(11*s*s-16*s**3+49*s**4-40*s**5),s)
assert all(v>=0 for v in rem.all_coeffs()) and rem.nth(0)==1
assert (-16)**2-4*9*11<0
# For s<=1, the subtracted cluster is >= s^2 (9s^2-16s+11)>0.
print('Cube branch: all four reduced inequalities pass identically.')

c=b/(1+s)**2
M=1+b+c
A=b+(1+b)*c
N=cancel(A**3-M*(1+b)**3*c**2).as_numer_denom()[0]
f0= -s**4+2*s**3+2*s**2+2*s-1
assert cancel(N-s**4*(1+s+s*s)**2*f0)==0
assert f0.subs(s,Q(1,2))>0
assert expand(f0.diff(s))==expand(4*s**2*(1-s)+2*s*s+4*s+2)
N=cancel(A**3*(1+c)-39*M*c**3).as_numer_denom()[0]
f1=16*s**4+32*s**3+40*s**2+24*s-31
assert cancel(N-s**6*(1+s+s*s)**2*f1)==0
assert f1.subs(s,Q(27,50))==Q(9116,390625)
assert all(v>=0 for v in Poly(f1.diff(s),s).all_coeffs())
# Partial bounds: use c<=1/4, c/b<=4/9, b>=1/4, b^3<=1.
assert Q(5,4)**3*(1-Q(1,4)**2)>1
assert Q(5,4)**3*(1-Q(4,9)**2)>1
print('Harmonic branch: all reduced inequalities pass on 27/50 <= s <= 1.')
for c in (s**2/(1+s)**2,s**3/(1+s**2)**2):
    assert cancel(c.subs(s,1/s)-c/(s*s))==0
print('Scaling/swapping symmetry verified.')
