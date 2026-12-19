from math import comb
import sympy as S
import sys
x,z,t=S.symbols('x z t');p=19
k=int(sys.argv[1]);gone=(1-pow(k,-1,19))%19
def form(E,C):
 q=[0,0,0,z,11*E+4*E*E,5,1]
 q[2]=S.Poly(-sum(comb(8+j,10)*q[j]*C**(j-2) for j in range(3,7)),x,z,modulus=19).as_expr()
 Q=S.Poly(-sum(q)*t**11+sum(v*t**j for j,v in enumerate(q)),t,x,z,modulus=19)
 return Q.exquo(S.Poly(t*t*(t-1),t,x,z,modulus=19)).as_expr()
def steps(P,a):
 U=S.Poly(P.subs(t,a),z)
 Q=S.Poly(P-P.subs(t,a),t,x,z,modulus=19).exquo(S.Poly(t-a,t,x,z,modulus=19))
 return (U.nth(1),U.nth(0)),Q.as_expr()
def emit(label,P,E,C,Z):
 m=P.degree()
 def arr(z):return [(int((S.Poly(z,x,modulus=19)%P).nth(j))%19) for j in range(m)]
 print(' '.join(map(str,[label,m,*[int(P.nth(i))%19 for i in range(m+1)],*arr(E),*arr(C),*arr(Z)])),flush=True)
def solve(label,E,C,A,B,D,F,except_x):
 P=S.Poly(A*F-B*D,x,modulus=19)
 if P.is_zero:print('zero determinant',label,file=sys.stderr);return
 for j,(f,m) in enumerate(P.factor_list()[1]):
  if any(f==S.Poly(x-i,x,modulus=19) for i in except_x):continue
  a,b,d,g=[S.Poly(z,x,modulus=19)%f for z in (A,B,D,F)]
  if a.is_zero:
   if not b.is_zero:continue
   a,b=d,g
  if a.is_zero:
   if b.is_zero:print('denominator-zero',label,j,f.as_expr(),file=sys.stderr)
   continue
  q=(-b*S.invert(a,f))%f
  emit(f'{label}:{j}',f,E,C,q.as_expr())
for j,C in enumerate([0,1,x,1+k*(x-1)]):
 P=form(x,C);(A,B),P=steps(P,x);(D,F),P=steps(P,1+k*(x-1))
 solve(f'C{j}',x,C,A,B,D,F,[0,1,gone])
for e in [0,gone]:
 g=(1+k*(e-1))%19;h=e or g
 assert h not in (0,1)
 for j,C in enumerate([0,1,h,x]):
  P=form(e,C);(A,B),P=steps(P,h)
  if C==x:
   (D,F),P=steps(P,C)
   solve(f'E{e}C{j}',e,C,A,B,D,F,[0,1,h])
  elif A%19:emit(f'E{e}C{j}',S.Poly(x,x,modulus=19),e,C,-B*pow(int(A)%19,-1,19)%19)
  elif not B%19:print('both zero',e,C,file=sys.stderr)
