exec(open('check_mult9_551_proj.py').read().split('K=S.solve')[0])
from itertools import product
k=S.solve(P.subs({a:0,b:1,t:1}),l)[0]
q=S.Poly(P.subs({a:0,b:1,l:k}),t,c,modulus=19).as_expr()
C=S.Poly(c*q.subs(t,c),c,modulus=19)
for f,_ in C.factor_list()[1]:
 if f.as_expr()==c:continue
 for d0 in (c,): # -3/8 = 2 in F19
  if not S.Poly(d0*q.subs(t,d0),c,modulus=19).rem(f).is_zero:continue
  ii=S.invert(S.Poly(k,c,modulus=19),f).as_expr()
  p=lambda g:S.Poly(g,c,modulus=19).rem(f).as_expr()
  print('profile',f.as_expr(),d0,'derivatives',[p(S.diff(q,t).subs(t,y)) for y in (0,1,c,d0)],flush=True)
  for aaa in (False,True):
   for ddd in ((False,True) if p(d0)==0 else (True,)):
    Y=(a,b,c) if aaa else (b,c)
    if not ddd:Y=tuple(y for y in Y if y!=d)
    X=S.symbols(f'X:{len(Y)}')
    V0={a:0,b:1,c:c}
    def form(R,N):return sum(j*ii**nu*S.prod(x**i for x,i in zip(U,ex)) for (w,nu,ex),j in R.items() if w==N)
    # Preserve c as independent coordinate during derivatives; K does not vary.
    rr=S.symbols('rr')
    def form(R,N):return sum(j*rr**nu*S.prod(x**i for x,i in zip(U,ex)) for (w,nu,ex),j in R.items() if w==N)
    F=[form(H,9).subs({d:c,e:c})]+[form(T,10).subs({d:c,e:c}).subs(t,y) for y in Y]
    G=[form(H,10).subs({d:c,e:c})]+[form(T,11).subs({d:c,e:c}).subs(t,y) for y in Y]
    if p(S.sympify(F[0]).subs(V0).subs(rr,ii)):print("initial H1",flush=True);continue
    assert all(p(S.sympify(j).subs(V0).subs(rr,ii))==0 for j in F)
    M=[(g+sum(S.diff(j,y)*x for y,x in zip(Y,X))).subs(V0).subs(rr,ii) for j,g in zip(F,G)]
    J=S.groebner([f.as_expr(),*M],*X,c,modulus=19)
    print(aaa,ddd,list(J),flush=True)
    from itertools import combinations
    jmat=S.Matrix([[S.diff(f0,y).subs(V0).subs(rr,ii) for y in Y] for f0 in F])
    assert any(p(jmat[list(I),:].det())!=0 for I in combinations(range(len(F)),len(Y)))
print('c-zero factors',S.Poly(q.subs(c,0),t,modulus=19).factor_list(),flush=True)
