import sympy as sy
a,b,c,d,e,A,B=sy.symbols('a b c d e A B')
v=sy.Matrix([a,b,c,d,e]);Y=sy.Matrix(sy.symbols('y:5'))
def sk(upper):
 M=sy.zeros(5);i=0
 for j in range(5):
  for k in range(j+1,5):M[j,k]=upper[i];M[k,j]=-upper[i];i+=1
 return M
def pf(M):
 def p(i,j,k,l):
  return M[i,j]*M[k,l]-M[i,k]*M[j,l]+M[i,l]*M[j,k]
 return sy.Matrix([(-1)**i*p(*(j for j in range(5) if j!=i)) for i in range(5)])
M=sk([A*b+B*a,d,-e,c,-c,d,-b,-b,a,0])
N=sk([a,b,0,c,c,-b,d,A*a-d,-B*a,e])
q=pf(M);r=pf(N)
def H(q):return sy.hessian(q.dot(Y),v)
if __name__=="__main__":
 for m,q,r in [(M,q,r),(N,r,q)]:
  assert m*q==sy.zeros(5,1) or (m*q).expand().is_zero_matrix
  G=(H(r).det(method='domain-ge')/2).expand()
  F=(q.jacobian(v).det(method='domain-ge')/2).expand()
  R=(m*Y).jacobian(v)
  ps=sy.Matrix([(-1)**j*sy.cancel(R.minor_submatrix(0,j).det(method='domain-ge')/Y[0]) for j in range(5)])
  val=ps.subs(dict(zip(Y,q)))
  print(sy.cancel(val[0]/(a*F)))
  assert (val-F*sy.cancel(val[0]/(a*F))*v).expand().is_zero_matrix
  vq=q.subs(dict(zip(v,ps)))
  print(sy.cancel(vq[0]/(G*Y[0])))
  assert (vq-G*sy.cancel(vq[0]/(G*Y[0]))*Y).expand().is_zero_matrix
  print('composition',sy.cancel(G.subs(dict(zip(Y,q)))/F**2))
  print('deg',len(str(F)),len(str(G)))
