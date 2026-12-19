exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
# All four ratios are distinct, nonzero and not 1. Their product with (t-1) must divide Q.
D=S.prod(t-y for y in (1,b,c,d,e)); F=S.Poly(S.rem(Q,D,t),t).all_coeffs()
print('raw distinct condition',len(F),[S.Poly(z,b,c,d,e).total_degree() for z in F],flush=True)
# If the two order-13/order-16 roots differ, the residue polynomial has another factor (t-e).
C=S.Poly(S.rem(Q,D*(t-e),t),t).all_coeffs()
J=S.groebner(C,b,c,d,e,modulus=19,order='grevlex',method='f5b')
print('four-distinct plus collision',len(J.polys),[z.total_degree() for z in J.polys],flush=True)
if J.is_zero_dimensional:
 L=J.fglm('lex');print('lex',len(L.polys),[z.total_degree() for z in L.polys],flush=True)
 open('223-outer-a-four-collision.log','w').write(str(list(L)))
