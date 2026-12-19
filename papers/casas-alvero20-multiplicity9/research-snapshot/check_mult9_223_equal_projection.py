exec(open('check_mult9_223_proj.py').read().split('for j in')[0])
from pathlib import Path
Z={e:1}; E=P.subs(Z)
A=E.subs(t,1)
V0=S.Poly(E-A,t,b,c,d,l,modulus=19)
# Divide by t-1 first. The d profile is nonzero and differs from e=1.
W=S.Poly(t-1,t,b,c,d,l,modulus=19);R=V0.exquo(W).as_expr()
T=S.Poly(R.subs(t,d),l);D=T.nth(1);N=-T.nth(0)
Q0=S.Poly(R,l); Q=S.Poly(D*Q0.nth(0)+N*Q0.nth(1),t,b,c,d,modulus=19).as_expr()
F=[S.Poly(Q.subs(t,x),b,c,d,modulus=19).as_expr() for x in (b,c)]
H7=ini(H,7).subs({e:1,g:1})
# Compute f*E(f) without retaining the f=1 factor twice.
G=f*(f-1)*Q.subs(t,f)
F.extend((H7,G))
print('projection degrees',*[S.Poly(x,b,c,d,f).total_degree() for x in F],flush=True)
# In the largest chart b,c,d are new pairwise distinct noncentral roots, not e=1.
Path('223-equal-proj.in').write_text('\n'.join(str(x).replace('**','^') for x in F)+'\n')
