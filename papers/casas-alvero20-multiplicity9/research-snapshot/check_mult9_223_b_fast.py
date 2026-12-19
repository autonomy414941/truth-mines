exec(open('check_mult9_223_b.py').read().split('Ag=S.Poly')[0])
A0=S.Poly(A,e); D=A0.nth(1); N=-A0.nth(0)
G=[]
for F0 in F:
 F1=S.Poly(F0,e)
 v=sum(F1.nth(i)*N**i*D**(F1.degree()-i) for i in range(F1.degree()+1))
 G.append(S.Poly(v,c,d,modulus=19).as_expr())
J=S.groebner(G,c,d,modulus=19,method='f5b')
print('generic compressed',len(J.polys),[p.total_degree() for p in J.polys],flush=True)
open('223-b-compressed.log','w').write(str(list(J)))
J=S.groebner([D,N,*F],c,d,e,modulus=19,order='grevlex',method='f5b')
print('exceptional',len(J.polys),[p.total_degree() for p in J.polys],flush=True)
if J.is_zero_dimensional:print('exceptional lex',list(J.fglm('lex')),flush=True)
