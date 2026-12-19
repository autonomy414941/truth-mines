exec(open('check_mult9_199_proj.py').read().split('for i,y')[0])
for i,y in [(0,a)]:
 sub=dict.fromkeys(U[:i],0);sub[y]=1
 l0=S.solve(P.subs(t,1).subs(sub),l)[0]
 P0=S.Poly(P.subs(sub).subs(l,l0),*U,modulus=19).as_expr()
 V=U[i+1:3]+(d,)
 h=S.Poly(ini(H,9).subs(e,c).subs(sub),*V,modulus=19).as_expr()
 pd=S.Poly(d*P0.subs(t,d),d)
 R=S.rem(pd.as_expr(),h,d)
 c0=S.resultant(R,h,d)
 c0=S.together(c0).as_numer_denom()[0]
 root=[x*P0.subs(t,x) for x in V[:-1]]
 for branch,q in [('equal',c0),('collision',c.subs(sub)*S.diff(P0,t).subs(t,c.subs(sub))),('zero',c.subs(sub))]:
  if V[:-1]:
   J=S.groebner(root+[q],*V[:-1],modulus=19)
   print(i,branch,[g.total_degree() for g in J.polys],flush=True)
   if branch!="equal":print(list(J),flush=True)
   if branch=="equal":
    print("factors",[(f.degree(),n) for f,n in S.Poly(J.polys[-1].as_expr(),c,modulus=19).factor_list()[1]],flush=True)
    with open("199-a-lex.log","w") as out:out.write(str(list(J)))
  else:print(i,branch,int(q)%19,flush=True)
