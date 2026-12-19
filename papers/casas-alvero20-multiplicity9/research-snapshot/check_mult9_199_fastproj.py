exec(open('check_mult9_199_proj.py').read().split('for i,y')[0])
for i,y in enumerate((a,b,c)):
 sub=dict.fromkeys(U[:i],0);sub[y]=1
 l0=S.solve(P.subs(t,1).subs(sub),l)[0]
 P0=S.Poly(P.subs(sub).subs(l,l0),*U,modulus=19).as_expr()
 h=ini(H,9).subs(e,c).subs(sub)
 print('case',i,'l',l0,'h',h,flush=True)
 V=U[i+1:4]
 roots=[x*P0.subs(t,x) for x in V]
 for title,eq in [('start',roots),('same',roots+[h]),('double-c',roots+[S.diff(P0,t).subs(t,c.subs(sub))])]:
  J=S.groebner(eq,*V,modulus=19,order='grevlex')
  print(title,len(J.polys),J.is_zero_dimensional,flush=True)
  if J.is_zero_dimensional:
   W=J.fglm('lex')
   print('last',[(f.degree(),j) for f,j in S.Poly(W.polys[-1].as_expr(),V[-1],modulus=19).factor_list()[1]],flush=True)
