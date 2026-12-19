exec(open('check_mult9_223_b.py').read().split('Ag=S.Poly')[0])
R=S.cancel((Q-A*t)/t**2)
Aa=S.Poly(A,e)
L=[S.Poly(R.subs(t,x),e) for x in (c,d)]
assert all(y.degree()<=1 for y in L)
B=[S.Poly(y.nth(0)*Aa.nth(1)-y.nth(1)*Aa.nth(0),c,d,modulus=19).as_expr() for y in L]
print('degrees',*[S.Poly(z,c,d).total_degree() for z in B],flush=True)
D=Aa.nth(1); N=-Aa.nth(0)
for name,F0 in [('generic',B),('exception',[D,N])]:
 J=S.groebner(F0,c,d,modulus=19,method='f5b')
 print(name,[x.total_degree() for x in J.polys],flush=True)
 open('223-b-contract-'+name+'.log','w').write(str(list(J)))
