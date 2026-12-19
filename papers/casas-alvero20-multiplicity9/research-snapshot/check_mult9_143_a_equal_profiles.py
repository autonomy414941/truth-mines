exec(open('check_mult9_143_a_chart.py').read().split('for br')[0])
from sympy.polys.agca.extensions import MonogenicFiniteExtension
L=S.sympify(open('143-a-equal-direct.log').read(),locals={'b':b,'c':c})
for f,_ in S.Poly(L[-1],c,modulus=19).factor_list()[1]:
 J=S.groebner([f.as_expr(),*L[:-1]],b,c,modulus=19)
 print('f',f.as_expr(),'bdegrees',[S.degree(g.as_expr(),b) for g in J.polys],flush=True)
 for tag,p in [('zero',Q.subs({d:c,t:0})),('coll',S.diff(Q,t).subs({d:c,t:c})),('K',K.subs(d,c))]:
    W=S.groebner([*J,p],b,c,modulus=19)
    if list(W)!=[1]:print(tag,list(W),flush=True)
