exec(open('check_mult9_223_equal_projection.py').read().split("print('projection")[0])
m,u=S.symbols('m u')
C=S.Poly(H7.subs({d:1+u,f:1+m*u}),u,m,modulus=19).as_expr()
A=S.Poly(C,u).nth(1);B=S.Poly(C,u).nth(2)
print('conic',A,B,'gcd',S.gcd(S.Poly(A,m,modulus=19),S.Poly(B,m,modulus=19)).as_expr(),flush=True)
V=(b,c,m)
pb=lambda p:S.Poly(p,*V,modulus=19)
B0=pb(B);d0=pb(B-A);f0=pb(B-m*A)
raw=F[:2]+[Q.subs(t,f)]
terms=[]
for r in raw:
 P0=S.Poly(r,d,f)
 n=P0.total_degree()
 q=pb(0)
 for (i,j),k in P0.terms():q+=pb(k)*d0**i*f0**j*B0**(n-i-j)
 while not q.is_zero and q.rem(B0).is_zero:q=q.exquo(B0)
 terms.append(q)
 print('degree/terms',q.total_degree(),len(q.terms()),flush=True)
Path('223-equal-conic.in').write_text('\n'.join(str(p.as_expr()).replace('**','^') for p in terms)+'\n')
