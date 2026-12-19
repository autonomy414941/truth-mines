import sympy as S
from itertools import product
from weighted_pivot import initial_forms
from pivot_lift import Ring
for word in product(range(3),repeat=4):
 n=max(word)
 if set(word)-{0}!=set(range(1,n+1)) or (2 in word and word.index(2)<word.index(1)):continue
 # 0=center, 1/2=at most two distinct inner roots; outer at slot 0.
 a,b,d,e=[i or None for i in word]
 W={9:a,10:b,11:0,12:d,16:e}
 U=S.symbols(f'x:{n+2}'); t=U[-1]; x=U[:-1]
 H,T=initial_forms(143,W,[1]*len(U),6,13,9)
 off=min(k[0] for k in H)
 def ini(R,N):
  return sum(k*pow(18,-nu,19)*S.prod(z**i for z,i in zip(U,j)) for (w,nu,j),k in R.items() if w==N)
 F=[ini(H,off)]+[ini(T,10).subs(t,z) for z in x]
 V=dict(zip(x,(1,)+(0,)*n))
 if any(int(S.sympify(f).subs(V))%19 for f in F):print(word,"initial",flush=True);continue
 M=S.Matrix([[int(S.diff(f,z).subs(V))%19 for z in x] for f in F])
 rank=max((k for k in range(1,len(x)+1) if any(M[list(i),list(j)].det()%19 for i in __import__('itertools').combinations(range(M.rows),k) for j in __import__('itertools').combinations(range(M.cols),k))),default=0)
 E=Ring(6,18).reject(143,W,[1]*(n+1),[(1,)]+[(0,)]*n,[off]+[10]*(n+1),5,9) if rank==len(x) else '-'
 print(word,M.tolist(),rank,E,flush=True)
 if rank==len(x):continue
 if n==2:
  def dd(N):
   g=ini(T,N);return S.cancel((g.subs(t,x[1])-g.subs(t,x[2]))/(x[1]-x[2]))
 else:dd=None
 Q=[ini(H,off+1)]+[ini(T,11).subs(t,z) for z in x]
 if dd:
  F.append(dd(10));Q.append(dd(11))
 M=S.Matrix([[int(S.diff(f,z).subs(V))%19 for z in x] for f in F])
 B0=S.Matrix([int(S.sympify(q).subs(V))%19 for q in Q])
 ker=[]
 for v in product(range(19),repeat=len(x)):
  if any(v) and next(k for k in v if k)==1 and all(j%19==0 for j in M*S.Matrix(v)):ker.append(S.Matrix(v))
 if not ker:
  JJ=S.groebner(list(M*S.Matrix(x)+B0),*x,modulus=19)
  if list(JJ)==[1]:print(word,"DD digit1",flush=True);continue
  assert len(JJ.polys)==len(x)
  d0=S.Matrix([-int(q.TC())%19 for q in JJ.polys]); assert all(j%19==0 for j in M*d0+B0)
  G=[ini(H,off+2)]+[ini(T,12).subs(t,z) for z in x]+[dd(12)]
  C=S.Matrix([int((10*(d0.T*S.hessian(S.sympify(f),x).subs(V)*d0)[0]+sum(S.diff(q,z).subs(V)*dj for z,dj in zip(x,d0))+S.sympify(g).subs(V)))%19 for f,q,g in zip(F,Q,G)])
  print('digit two',word,S.groebner(list(M*S.Matrix(x)+C),*x,modulus=19),flush=True); continue
 assert len(ker)==1
 k=ker[0]
 B=S.Matrix([int(10*(k.T*S.hessian(S.sympify(f),x).subs(V)*k)[0])%19 for f in F])
 def rk(M):
  from itertools import combinations
  return max((q for q in range(1,min(M.shape)+1) if any(M[list(i),list(j)].det()%19 for i in combinations(range(M.rows),q) for j in combinations(range(M.cols),q))),default=0)
 print('quadratic',word,rk(M),rk(M.row_join(B)),rk(M.row_join(B).row_join(B0)),flush=True)
