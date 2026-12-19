exec(open('check_mult9_223_proj.py').read().split('for j in')[0])
from itertools import product
Z={a:1};K=S.solve(P.subs(Z).subs(t,1),l)[0]
Q=S.Poly(P.subs(Z).subs(l,K),t,b,c,d,e,modulus=19).as_expr()
HH=ini(H,7).subs({a:1,g:e})
V=(b,c,d,e)
for js in sorted(product(range(6),repeat=4),key=lambda j:max(j)):
 m=max(js)
 if m>3:continue
 if set(js)-{0,1}!=set(range(2,m+1)) or any(js.index(i)>js.index(i+1) for i in range(2,m)):continue
 Y=S.symbols(f'y:{max(m-1,0)}');xx=[0,1,*Y]; Z0=dict(zip(V,[xx[j] for j in js]))
 p=Q.subs(Z0);D=S.prod(t-x for x in xx[1:])
 F=S.Poly(S.rem(p,D,t),t).all_coeffs()
 # If e and g agree as actual roots, H7 gives a quadratic restriction on f.
 w=HH.subs(Z0)
 n0=f*p.subs(t,f)
 w=S.Poly(w,f);red=S.rem(n0,w.as_expr(),f)
 fin=S.resultant(w.as_expr(),red,f)
 fin=S.together(fin).as_numer_denom()[0]
 for mode,x in [('equal',fin),('zero',p.subs(t,0)),('double',S.diff(p,t).subs(t,xx[js[-1]]))]:
  if mode=='zero' and js[-1]!=0:continue
  if mode=='double' and js[-1]==0:continue
  L=[*F,x]
  if not Y:
   if all(int(s)%19==0 for s in L):print(js,mode,'point',flush=True)
   continue
  J=S.groebner(L,*Y,modulus=19)
  if list(J)==[1]:continue
  sep=S.prod([y*(y-1) for y in Y]+[v-y for i,v in enumerate(Y) for y in Y[i+1:]])
  if J.reduce(sep**3)[1]==0:continue
  print(js,mode,[z.total_degree() for z in J.polys],flush=True)
  open('223-outer-'+''.join(map(str,js))+'-'+mode+'.log','w').write(str(list(J)))
