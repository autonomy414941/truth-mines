import sympy as S
from weighted_pivot import initial_forms,show
v,x=S.symbols('v x')
D=13+11*v;Q=D*(x**10-2*x+1)+2*(x*x+13*x-14)
factors=[f.as_expr() for f,_ in S.Poly(v*Q.subs(x,v),v,modulus=19).factor_list()[1]]

for mask in (91,363,563,795):
    ks=[k for k in range(9,19) if mask>>(k-9)&1]
    H,T=initial_forms(mask,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),8,10,9)
    C=show(H,9)
    U=(1,v,*S.symbols(f'u2:{len(ks)}'))
    h=S.Poly(sum(c*S.prod(z**i for z,i in zip(U,j)) for j,c in C.items()),*U[1:],modulus=19).as_expr()
    V=[u for u in U[2:] if h.coeff(u)]
    y=V[0];b=int(h.coeff(y));r=-(h-b*y)*pow(b,-1,19)
    for F in factors:
        eq=[F,*[S.expand((u*Q.subs(x,u)).subs(y,r)) for u in V]]
        J=S.groebner(eq,*V[1:],v,modulus=19)
        print(mask,[ks[U.index(u)] for u in V],F,'=>',list(J),flush=True)
