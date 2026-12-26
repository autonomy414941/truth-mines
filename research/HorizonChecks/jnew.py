from stable import *
c=R*z
pp=z*(R*z*z+3*R-4*n*n)/(2*g)
J0=xx+n*yy+pp*V
div0=div(s.S(1),n,pp)
def test(q):
 q=q.subs(k,ld)
 coeff(q.subs({X:0,Y:0,Z:0,F:0,C[1]:0,C[2]:0,V[1]:0,V[2]:0}),[C[0],V[0],T])
 coeff(q.subs({C[0]:0,V[0]:0,T:0}),[C[1],C[2],V[1],V[2],X,Y,Z,F])
if __name__=='__main__':
 test(div0-n*s.trace(KL*KL)-2*n*(2*R-n*n)*mm(V)/(g*g))
