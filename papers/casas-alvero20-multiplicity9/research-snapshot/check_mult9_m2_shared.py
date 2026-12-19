import sympy as S
from weighted_pivot import initial_forms,show
v,x,a=S.symbols('v x a');Q=(13+11*v)*(x**10-2*x+1)+2*(x*x+13*x-14)
F=S.Poly(v*Q.subs(x,v),v,modulus=19)
for s in (91,563):
    ks=[k for k in range(9,19) if s>>(k-9)&1]
    h,q=initial_forms(s,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),8,10,9)
    U=(1,v,a,v,v,0);H=sum(c*S.prod(z**i for z,i in zip(U,k)) for k,c in show(h,10).items())
    R=S.Poly(S.resultant(H,a*Q.subs(x,a),a),v,modulus=19)
    print(s,H,F.gcd(R).factor_list(),flush=True)
    for f,_ in F.gcd(R).factor_list()[1]:
        G=S.groebner([f.as_expr(),H,a*Q.subs(x,a)],a,v,modulus=19)
        print('surviving',list(G),flush=True)
