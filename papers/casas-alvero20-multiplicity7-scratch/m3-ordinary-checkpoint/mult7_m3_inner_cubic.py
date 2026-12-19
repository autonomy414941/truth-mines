from math import comb
import sympy as S
b,c,t=S.symbols('b c t')
P=lambda x,*e:S.Poly(x,*e,modulus=19)
Q=t**3-10*c*t*t+(14*b*c+12*b*b)*t
D=3*b+11;v=-(8*b*b+5)/D
A=P(S.fraction(S.cancel((Q.subs(t,b)-Q.subs(t,1)).subs(c,v)))[0],b)
B=P(S.fraction(S.cancel((Q.subs(t,c)-Q.subs(t,1)).subs(c,v)))[0],b)
assert S.gcd(A,B).degree()==0
assert (8*9**2+5)%19 and all((13*k**3-12*k*k-1)%19 for k in [4,-4])
assert (-9*3**3+10*3-1)%19
assert (4*pow(10,10,19)+5)%19==3
print('m3 inner cubic, special zero ratios, and mixed a-inner outer-b test passed')
for q in [5*t**12+t**3-6,(5-8*t)*t**12-9*t**3-t-6,(5+8*t*t)*t**12-6*t**3-t*t-6]:
 print(P(q,t).factor_list())
