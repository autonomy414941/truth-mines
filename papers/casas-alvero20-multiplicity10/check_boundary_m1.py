"""First ramified boundary, with all Hasse coefficients regenerated."""
import sympy as S
from check_masks import initial_mask,h_residue
from weighted_descent import initial_forms

def expr(R,weight,K,X):
    return sum(c*pow(K,1-v,19)%19*S.prod(x**i for x,i in zip(X,key))
               for (w,v,key),c in R.items() if w==weight)

for mask in (181,397):
    ks=[k for k in range(10,19) if mask>>(k-10)&1]
    X=S.symbols(f'u0:{len(ks)}'); W=S.Symbol('W')
    h,q=initial_forms(mask,{k:i for i,k in enumerate(ks)},[1]*(len(ks)+1),8,10)
    L=h_residue(initial_mask(mask),11);K=L*pow(2,-1,19)%19
    H0,H1=[expr(h,n,K,(*X,W)) for n in (9,10)]
    E0,E1=[expr(q,n,K,(*X,W)) for n in (9,10)]
    P=W**9+2*W-3
    assert S.Poly(E0.subs(X[0],1)-K*P,*X,W,modulus=19).is_zero
    x=X[1:];subs={X[0]:1};h0=S.Poly(H0.subs(subs),*x,modulus=19).as_expr()
    e=S.expand(E1.subs(subs))
    V0=-e.subs(W,1)*pow(8*K%19,-1,19)
    g=lambda u:S.Poly(u,W,modulus=19)
    I=g(S.invert(g((9*K*W**8+L)*W),g(P)).as_expr()*W).as_expr()
    C=H1.subs(subs)+H0.coeff(X[0])*V0
    C+=sum(h0.coeff(v)*I.subs(W,v)*(11*L*V0-e.subs(W,v)) for v in x)
    y=next(v for v in x if h0.coeff(v));b=int(h0.coeff(y));r=-(h0-b*y)*pow(b,-1,19)
    T=[u for u in x if u!=y]
    G=S.groebner([S.expand((u*P.subs(W,u)).subs(y,r)) for u in x],*T,modulus=19)
    R=S.groebner([*G,G.reduce(S.expand(C.subs(y,r)))[1]],*T,modulus=19)
    assert list(R)==[1],list(R)
    print(mask,list(R),flush=True)
print('PASS: generated first-digit arithmetic for both remaining m=1 boundary masks')
