from math import comb
for s in (199,551,143,223,328,640,648):
 g=[0]*20
 for k in range(18,1,-1):
  if k<9 or s>>(k-9)&1:g[k]=(-comb(20,k)//19-sum(comb(j,k)*g[j] for j in range(k+1,19)))%19
 print(s,[k for k in range(9,19) if s>>(k-9)&1],[(comb(20,k)//19+sum(comb(j,k)*g[j] for j in range(k,19)))%19 for k in range(9,19)])
import sympy as S
from weighted_pivot import initial_forms
for s,m in [(199,3),(551,3),(143,4),(223,5)]:
 ks=[k for k in range(9,19) if s>>(k-9)&1]
 U=S.symbols(f'x0:{len(ks)+1}')
 e=10-m
 H,T=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*len(U),e,10,9)
 def form(R,N):
    return S.Poly(sum(c*S.prod(x**i for x,i in zip(U,ex)) for (w,j,ex),c in R.items() if w==N),*U,modulus=19).as_expr()
 print('MASK',s,'H min',min(k[0] for k in H),'E min',min(k[0] for k in T))
 print('H',form(H,min(k[0] for k in H)),'E',form(T,10),flush=True)
 if s!=199:continue
 t=U[-1]
 P=form(T,10).subs(U[4],U[2])
 print("GB199",flush=True)
 J=S.groebner([x*P.subs(t,x) for x in U[:4]],*U[:4],order='grevlex',modulus=19)
 print(len(J.polys),J.is_zero_dimensional,[(g.total_degree()) for g in J.polys],flush=True)
