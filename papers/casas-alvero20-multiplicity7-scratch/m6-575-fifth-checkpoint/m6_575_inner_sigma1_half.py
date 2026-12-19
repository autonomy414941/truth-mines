from itertools import product,combinations
import ast,re
exec(open('m6_575_inner_scale_one_zero_quadratic.py').read().split('frames=[]')[0])
for line in open('m6-575-inner-two-scale-sigma1.log'):
 if not line.startswith('Half-or-deeper'):continue
 m=re.fullmatch(r'Half-or-deeper (\([^)]*\)) (\([^)]*\)) (.+) lambda² (\([^)]*\)) (\[.+\]) (\[.+\])\n',line)
 d,r,rho,k,roots,vec=[ast.literal_eval(s) for s in m.groups()]
 P=(1,0,1);F=Field(1,1,P);solutions=[a for a in product(range(19),repeat=2) if F.fmul(a,a)==k]
 if solutions:
  i=(0,1); embed=lambda a:a
 else:
  A,B=k;assert B
  P=((A*A+B*B)%19,0,(-2*A)%19,0,1);F=Field(1,1,P);i=(-A*pow(B,-1,19)%19,0,pow(B,-1,19),0)
  solutions=[(0,1,0,0),(0,18,0,0)]
  def embed(a):return F.fadd((a[0],0,0,0),i,a[1])
 n=len(P)-1;O=(1,)+(0,)*(n-1);Z=(0,)*n
 R=ExtRing(2,O,P,precision=15)
 A={j:(None if x==(0,0) else roots.index((x,w))) for j,(x,w) in zip([7,8,9,10,11,12,16],[( (1,0),0),(rho[0],1),(rho[1],1),(d,0),(rho[2],1),(rho[3],1),(r,0)])}
 R.hasse_mark=A[7];R.pairs=[(i,j) for i,j in combinations(range(len(roots)),2) if roots[i][1]==roots[j][1]==1]
 T=lambda S:R.evaluation(575,A,S,[2]*len(roots),7)
 off=[4]+[14]*len(roots)+[12]*(1+len(R.pairs))
 at=lambda S,h:[R.digit(x,b+h) for x,b in zip(T(S),off)]
 scale=(-pow(6*r[0],-1,19))%19
 for lam in solutions:
  S=[R.add(R.monomial(embed((scale*x[0]%19,scale*x[1]%19)) if w==0 else Z,0),R.monomial(F.fmul(lam,embed(v)),1)) for (x,w),v in zip(roots,vec)]
  assert at(S,1)==[Z]*len(off)
  J=[]
  for k in range(len(roots)):
   U=S[:];U[k]=R.add(U[k],R.monomial(O,2));J.append([R.fadd(x,y,-1) for x,y in zip(at(U,2),at(S,2))])
  J=list(map(list,zip(*J))); piv,C,A1=solve(R,J,at(S,2));assert C is not None
  Z0=[R.add(x,R.monomial(v,2)) for x,v in zip(S,C)]
  B=at(Z0,3);cols=[]
  for f in range(len(roots)):
   if f in piv:continue
   v=[Z]*len(roots);v[f]=O
   for p,j in zip(piv,range(len(piv))):v[p]=R.fadd(Z,A1[j][f],-1)
   U=[R.add(x,R.monomial(y,2)) for x,y in zip(Z0,v)]
   cols.append([R.fadd(x,y,-1) for x,y in zip(at(U,3),B)])
  Jnew=[row+list(col) for row,col in zip(J,zip(*cols))] if cols else J
  P3,C3,_=solve(R,Jnew,B)
  print('HALF',d,r,rho,P,lam,'rank',len(piv),len(P3), 'inconsistent', C3 is None,flush=True)
