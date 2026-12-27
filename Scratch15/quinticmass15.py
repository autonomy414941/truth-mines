import sympy as s
q,Y,a,c=s.symbols('q Y a c');p=1/q
h=p*c
P=1+p+p**2+p**3+p**4
S=(p+1)**2*h
B=(p*p+p+1)*h
D=h*h
G=P-S+D-h
u=lambda Y:(p-1)*Y/(1-Y)
N=s.cancel((1-Y)*(1-Y**3)*(1-q)*q**4*(G+u(Y)*(S-D)+u(Y**3)*(B-D)+u(Y)*u(Y**3)*D))
print('N',s.collect(N.expand(),Y))
def expand0(t):
 b=s.Symbol('b')
 z=t.subs(c,1+q-a).subs({q:b**2,a:a*b}).expand().series(b,0,3).removeO().subs(b,1)
 return s.collect(z,a)
L1=1-a*Y+q*Y**2;L3=L1.subs(Y,Y**3)
print(s.factor(expand0(N-L1*L3)))
print(s.factor(N.subs(Y,1)))
print('Nhalf',s.factor(N.subs(q,Y**2)))
print('Nthird',s.factor(N.subs(q,Y**3)))
X=s.symbols('X')
N=s.cancel((1-Y)*(1-X)*q**4*(G+u(Y)*(S-D)+u(X)*(B-D)+u(Y)*u(X)*D))
print('NXY',s.collect(N.expand(),[X,Y]))
print('ext',s.factor(expand0(N-L1*L1.subs(Y,X))))
print('X=q',s.factor(N.subs(X,q)));print('Y=q',s.factor(N.subs(Y,q)))
