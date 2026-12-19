import sympy as S
x,d,e=S.symbols('x d e')
print('c=0, d=1, e=10:',(4*pow(10,8,19)+14*10)%19)
# c=1, b=0, E0=E1=E2=0
N=5+4*d*d;D=8*d-4
q3=8*d*d+3*d*e
L=-16+2*e-q3
P=L*x**9+16*x*x-2*e*x+q3
def conv(p):return S.Poly(S.together(p.subs(e,N/D)).as_numer_denom()[0],d,modulus=19)
A=conv(P.subs(x,d));B=conv(P.subs(x,e))
Z=S.gcd(S.Poly(d,d,modulus=19)*A,S.Poly(N,d,modulus=19)*B)
print('c=1 candidates',S.factor_list(Z)[1])
for T,k in S.factor_list(Z)[1]:
 print('factor',T.degree(),*(int(T.nth(i))%19 for i in range(T.degree()+1)))
