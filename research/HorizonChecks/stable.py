from generalpl import *
J=Ss*xx+Ws*yy+ps*V
P0=C-z*V/g
A0=m*(C-z*V/(2*g))
KL=K+B*P0.T+P0*B.T-ld*s.eye(3)
dQ=(s.trace(KL*KL)/2+(m*m+4-8*n*n)*mm(V)/(4*g*g)+div(Ss,Ws,ps)-(n*P0+A0).dot(J)-mm(J)/2+gadd(S0s).dot(xx)+gadd(W0s).dot(yy)+gadd(p0s).dot(V))
ev=[C[0],V[0],T,C[1],V[1],V[2],X,Y,Z,F]
def canon(expr):return expr.subs(k,ld).subs(C[2],0).subs(R,m*m/2)
def mat(expr):return s.hessian(canon(expr),ev)/2
if __name__=='__main__':
 E=mat(dQ)
 print('hess',flush=True)
 import pickle
 pickle.dump(E,open('staM','wb'))
