import sympy as S
x,h,j=S.symbols('x h j')
d=1+h;c=1+j*h;u=1-h
red=lambda p:S.Poly(S.rem(p,j*j-3,j),h,j,modulus=19).as_expr()
p=-3*x**5-2*x**4+(8*d*d+3*d)*x**3+(-5*c**3-4*c*c-4*c*d*d+8*c*d)*x*x
D=sum(x**i for i in range(12))
F=S.div(p-p.subs(x,1),x-1,x)[0]
A=red(D.subs(x,d)-D.subs(x,u))
B=red(F.subs(x,u)-F.subs(x,d))
L=red(-B*D.subs(x,d)-A*F.subs(x,d))
W=red(B*D.subs(x,c)+A*F.subs(x,c)+L)
def norm(z):return S.Poly(red(z*z.subs(j,-j)),h,modulus=19)
print('W=',W,flush=True);print('norm W factors',S.factor_list(norm(W))[1],flush=True)
print('gcd A, norm B',S.gcd(S.Poly(A,h,modulus=19),norm(B)),flush=True)
print('c=0 may skip W; h^2=1/3, norm special',S.factor(3*h*h-1,modulus=19),flush=True)
for P,j in S.factor_list(norm(W)*S.Poly(3*h*h-1,h,modulus=19))[1]:
 with open('m5-798-e1-cn.in','a') as f: print(P.degree(),1,*(int(P.nth(k))%19 for k in range(P.degree()+1)),file=f)
