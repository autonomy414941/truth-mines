exec(open('check_mult9_223_three_gaps.py').read().split('for raw')[0])
for raw in ((1,1,0,2,2,2,2),(1,10,0,1,1,1,1),(1,8,8,3,0,1,0)):
 W={};vs=[]
 for k,v in zip([9,10,11,12,13,15,16],raw):
  if not v:W[k]=None;continue
  if v not in vs:vs.append(v)
  W[k]=vs.index(v)
 X=S.symbols(f'x:{len(vs)+1}');Y=X[:-1];t=X[-1];Z=dict(zip(Y,vs))
 H,T=initial_forms(223,W,[1]*len(X),3,11,9); R=S.symbols('r')
 def form(A,d0,j):
  return S.sympify(sum(c*R**(p-1)*S.prod(x**i for x,i in zip(X,k)) for (w,p,k),c in A.items() if w==d0+j))
 def rows(j):return [form(H,5,j)]+[form(T,8,j).subs(t,y) for y in Y]
 F,D,Q=rows(0),rows(1),rows(2)
 def ev(q):
  x=S.sympify(q).subs(Z);return int(x.p)*pow(int(x.q),-1,19)%19
 J=S.Matrix([[ev(S.diff(f,y)) for y in Y[1:]] for f in F])
 B=S.Matrix([ev(f.subs(R,0)) for f in D]);B1=S.Matrix([ev(S.diff(f,R)) for f in D])
 M=J.row_join(B1);n=M.cols
 I=next(list(i) for i in combinations(range(M.rows),n) if M[list(i),:].det()%19)
 Inv=M[I,:].inv_mod(19)
 v=(-Inv*B[I,:]).applyfunc(lambda x:int(x)%19)
 assert all(int(w)%19==0 for w in M*v+B); assert v[-1]
 def ev2(q):return ev(S.sympify(q).subs(R,v[-1]))
 Y0=Y[1:];h=v[:-1,:]
 A=S.Matrix([ev2(10*(h.T*S.hessian(f,Y0)*h)[0]+sum(S.diff(d,y)*z for y,z in zip(Y0,h))+g) for f,d,g in zip(F,D,Q)])
 print(raw,'first solve',list(v),'second ranks',rk(M),rk(M.row_join(A)),flush=True)
