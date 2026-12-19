import sympy as S
b,c,d,e,X=S.symbols('b c d e X')
q2=-5*c**3-4*c*c*e-4*c*d*d+8*c*d*e
P=-3*X**5-2*e*X**4+(8*d*d+3*d*e)*X**3+q2*X**2+(3*b**4+7*b**3*e+(d*d-2*d*e)*b*b+10*q2*b)*X
with open('m5-798-inner-special-atlas.in','w') as w:
 for E,D,fix in [(1,0,None),(1,1,None),(0,1,None),(0,0,1),(0,0,0)]:
  sub={e:E,d:D}
  if fix is not None:sub[c]=fix
  Q=S.expand(P.subs(sub)-P.subs(sub).subs(X,1))
  F=[b*Q.subs(X,b)]
  if fix is None:F.append(c*Q.subs(X,c))
  if not E and not D and not fix:F=[b-1,c]
  G=list(S.groebner(F,c,b,modulus=19,order='lex'))
  if fix==1:G.append(c-1)
  bi=next(p for p in reversed(G) if not p.has(c))
  for B,n in S.factor_list(S.Poly(bi,b,modulus=19))[1]:
   print(E,D,B.degree(),len(G),*(int(B.nth(i))%19 for i in range(B.degree()+1)),file=w)
   for p in G:
    T=S.Poly(p,c,b,modulus=19).terms(); print(len(T),*(v for (i,j),k in T for v in (i,j,int(k)%19)),file=w)
 print('encoded',flush=True)
