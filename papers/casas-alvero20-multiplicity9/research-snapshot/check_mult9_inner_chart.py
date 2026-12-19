import sympy as S
from weighted_pivot import initial_forms
for s,m in [(199,3),(551,3),(143,4),(223,5)]:
 K=[k for k in range(9,19) if s>>(k-9)&1]
 U=S.symbols(f'x:{len(K)+1}'); t=U[-1]
 H,T=initial_forms(s,dict(zip(K,range(len(K)))),[1]*len(U),10-m,10,9)
 P=S.Poly(sum(k*S.prod(x**i for x,i in zip(U,j)) for (w,p,j),k in T.items() if w==10 and p==1),*U,modulus=19).as_expr()
 assert P.free_symbols<={*U[:m],t}
 for i,y in enumerate(U[:m]):
    sub=dict.fromkeys(U[:i],0);sub[y]=1
    eq=[(x*P.subs(t,x)).subs(sub) for x in U[:m]]
    V=U[i+1:m]
    r=list(S.groebner(eq,*V,modulus=19)) if V else [int(q)%19 for q in eq]
    print(s,i,r,flush=True)
