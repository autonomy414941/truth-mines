import sympy as S,sys
from math import comb
from pathlib import Path
k=int(sys.argv[1]);t,e,c,z=S.symbols('t e c z');g=1+k*(e-1) if k else 1
u,v=(e,g) if k else (1,e)
in0=[S.sympify(x.replace('^','**')) for x in Path(f'mult8-m6-f1-{k}-AB.in').read_text().splitlines()]
q=[0,0,0,z,11*e+4*e*e,5,1]
q[2]=S.Poly(-sum(comb(8+j,10)*q[j]*c**(j-2) for j in range(3,7)),e,c,z,modulus=19).as_expr()
fun=lambda x:sum(q[j]*sum(x**i for i in range(j)) for j in range(2,7))
L=lambda x:sum(x**i for i in range(11))
# Use already divided D, multiply by anchor gap to avoid rational functions.
D=S.Poly(L(v)-L(u),e,modulus=19).as_expr()
Ln=S.Poly(fun(u)-fun(v),e,c,z,modulus=19).as_expr()
p=[0,-D*fun(u)-Ln*L(u),*[D*x for x in q[2:]]];p[0]=-Ln-sum(p)
Q=Ln*t**11+sum(x*t**i for i,x in enumerate(p))
O=[*in0[:2],Q]+[sum(comb(8+i,j)*p[i]*t**(8+i-j) for i in range(j-8,7)) for j in (8,9,11)]+[p[1],p[3],Ln,D,c,c-1,c-e,c-g]
O=[S.Poly(x,t,z,c,e,modulus=19) for x in O]
F=[list(map(int,x.split())) for x in Path(f'mult8-m6-f1-{k}-AB-factors').read_text().splitlines()]
print(len(F))
for d,m,*f in F:
 factor=S.Poly(sum(x*e**i for i,x in enumerate(f)),e,modulus=19)
 print(d,*f)
 for p0 in O:
  w={}
  for (i,j,r,h),a in p0.terms():w[i,j,r]=w.get((i,j,r),0)+a*e**h
  w={key:S.Poly(x,e,modulus=19)%factor for key,x in w.items()}
  T=[(*key,*[int(a.nth(i))%19 for i in range(d)]) for key,a in w.items() if not a.is_zero]
  print(len(T))
  for r in T:print(*r)

