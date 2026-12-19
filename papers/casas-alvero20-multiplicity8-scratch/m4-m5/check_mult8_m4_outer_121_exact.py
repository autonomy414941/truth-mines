exec(open('check_mult8_m3_two.py').read().split('for mask in ')[0])
mask=399;ks=[k for k in range(8,19) if mask>>(k-8)&1];A=[z,z,w,z,w,z]
H,f=rows(dict(zip(ks,A)));H,fz,fw=[saturate(q,vs) for q in [H,f(z),f(w)]]
R=[S.resultant(H,F,w) for F in [fz,fw]];assert all(R)
R=[S.Poly(saturate(q,[z,z-1]),z) for q in R]
for p in (101,103,107):
 P=[S.Poly(q,z,modulus=p) for q in R]
 if all(q.degree()==r.degree() for q,r in zip(P,R)) and S.gcd(*P).degree()==0:
  print(mask,p,[q.degree() for q in P],flush=True);break
else:print('unresolved',flush=True)
