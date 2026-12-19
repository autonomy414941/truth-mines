exec(open('check_mult9_223_inner_a.py').read().split('for js')[0])
for js in sorted(product(range(6),repeat=4),key=lambda j:max(j)):
 m=max(js)
 if set(js)-{0,1}!=set(range(2,m+1)) or any(js.index(i)>js.index(i+1) for i in range(2,m)):continue
 Y=S.symbols(f'y:{max(m-1,0)}')
 XX=[0,1,*Y]
 Z0=dict(zip(V,[XX[j] for j in js]))
 p=P.subs(Z).subs(Z0)
 D=S.prod(t-x for x in XX[1:])
 F=S.Poly(S.rem(p,D,t),t).all_coeffs()
 if not Y:
  if all(int(x)%19==0 for x in F):print(js,'point',flush=True)
  continue
 J=S.groebner(F,*Y,modulus=19)
 if list(J)==[1]:continue
 # Insist that the designated residue ratios be unequal and noncentral.
 sep=S.prod([x*(x-1) for x in Y]+[x-y for i,x in enumerate(Y) for y in Y[i+1:]])
 if J.reduce(sep**4)[1]==0:continue
 print(js,[g.total_degree() for g in J.polys],list(J),flush=True)
 open('223-inner-p-'+''.join(map(str,js))+'.log','w').write(str(list(J)))
