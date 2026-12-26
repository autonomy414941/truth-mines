import sympy as s
R,n,z,b=s.symbols('R n z b', real=True)
g=1+z**2
d=n*n+1-R*g/2
A=R/2
H=R-1-n**2
B=s.Matrix([b,0,0])
C=s.Matrix(s.symbols('C1:4'))
V=s.Matrix(s.symbols('V1:4'))
T,X,Y,Z,F,k=s.symbols("T X Y Z F k")
K=s.Matrix([[T,X,Y],[X,-T/2+Z,F],[Y,F,-T/2-Z]])
K-=B*C.T+C*B.T-2*s.eye(3)*(B.dot(C))/3
K+=k*s.eye(3)/3
mm=lambda a:s.expand(a.dot(a))
E=(H+d)*C+A*z*V
D=V-z*C
U=A*(V-2*z*C)
y=(n*z*V+B.cross(V))/g
w=B.cross(C)+(n*V-z*B.cross(V))/g
l=y-n*C
ld=-s.cancel(B.dot(l)/n)
wd=-s.cancel(B.dot(w)/n)
a=(E+K*B)/n
xx=K*B-k*B+b*b*C
yy=y+ld/n*B
k2=s.trace(K*K)
def grad(f):
 return f.diff(n)*n*a+f.diff(R)*(-2*R*l)+f.diff(z)*(2*w+2*z*l)
def div(S,W,p):
 vv=2*l.dot(V)+4*w.dot(C)
 dv=n*(k2-k*k)+2*n*C.dot(K*B)+2*n*(ld**2+wd**2)-3*R*B.dot(C.cross(V))
 dy=2*(mm(w)-wd**2)+R*(mm(D)-mm(C))-a.dot(l)+n*a.dot(C)-2*ld/n*a.dot(B)
 return S*dv+W*dy+p*vv+grad(S).dot(xx)+grad(W).dot(yy)+grad(p).dot(V)
def red(Q): 
 num,den=s.fraction(s.together(Q))
 P=s.Poly(s.expand(num),b)
 return s.factor(sum(x*d**(j//2)*b**(j%2) for (j,),x in P.terms())/den)
def coeff(Q,vs,reduce=red):
 M=s.hessian(Q,vs)/2
 for i,a0 in enumerate(vs):
  for j,a1 in enumerate(vs[i:],i):
   x=reduce(M[i,j])
   if x!=0:
    print(a0,a1,x,flush=True)
 return M.applyfunc(reduce)
def model(S,W,p):
 print('radial')
 v=div(S,W,p)
 rad=coeff(v.subs({T:0,C[0]:0,V[0]:0,C[2]:0,V[1]:0,Y:0,Z:0,F:0}),[C[1],V[2],X])
 print('radial det',red(rad[1:,1:].det()))
 print('axial')
 ax=coeff(v.subs({X:0,C[1]:0,V[1]:0,C[2]:0,V[2]:0,Y:0,Z:0,F:0}),[C[0],V[0],T])
 print('axial det',red(ax.det()))
if __name__=='__main__':model(s.Integer(1),n,z*(R*z**2+3*R-4*n**2)/(2*g))
