from jnew import *
from curlS import divA,Ae
M=2*R
p=R-1
tm=m*n
mu=n/m
da=m*C
bb=M*d
dv=m*V/g
bv=m*B.cross(dv)
YY=M*yy-tm*z*dv
dt=m*n*(a-l)
dp=-M*l
dc=M*w
def bg(u,v,y):return u*dp+v*dt+y*dc
def bh(f):return grad(f)-m*l*f.diff(m)
def char(u):return s.factor(u.subs(m**2,2*R))
def dc0(J,di):return M*(di+l.dot(J))
divv=2*mu*M*dv.dot(da-z*dv)
bY=dc0(M*yy,M*div(s.S(0),s.S(1),s.S(0))+grad(M).dot(yy))-tm*z*divv-M*bh(tm*z).dot(dv)
DD=m*B.cross(dt)-p*M*Ae+(p*tm-mu*bb)*dv-c*YY
bD=M*dt.dot(R*g*dv-2*c*da)-p*dc0(M*Ae,M*divA+grad(M).dot(Ae))-M*M*dp.dot(Ae)+(p*tm-mu*bb)*divv+M*bh(p*tm-mu*bb).dot(dv)-c*bY-M*dc.dot(YY)
def conv(f):return s.factor(s.cancel(f.subs(R,m*m/2)))
base={C[0]:0,C[1]:1,C[2]:0,T:0,X:0,Y:0,Z:0,F:0,k:0,V[0]:0,V[1]:0,V[2]:0}
def lin(f):
 f=f.subs({X:X+b*z*V[1]/g,Y:Y+b*z*V[2]/g})
 print('zero',conv(red(f.subs(base))))
 for j,sc in zip([V[1],V[2],X,Y],[M*m**2/g,-m*b*M*m**2/g,M*m**2*b,-M*m**3*b**2]):
  print(j,conv(red(s.cancel(f.diff(j).subs(base)/sc))))
if __name__=='__main__':
 print('divY')
 lin(bY)
 print('divD')
 lin(bD)
 print('J identity')
 for val in [m*J0,YY,DD]:print([conv(red(i.subs(k,ld))) for i in val])
