import sympy as S
t,k,L=S.symbols('s k L',positive=True);b=k*k; F=1+b*t*t;d=1+b
a=4/d;om=k/2;kap=(1-b)/4
x=b*(1-t*t)/F
y=k*d*t/F
X=x/om**2
V=(kap-y.diff(t)/(2*a*om))**2/x
K=-X.diff(t,2)/(2*a*a)
U=S.sqrt(F)
res=S.factor(K-V-(X*U.diff(t)).diff(t)/(a*a*U))
if __name__=='__main__':
 print('V',S.factor(V));print('res',res)
 print(S.factor(res/(1-b)))
 v=L*y/S.sqrt((1+L*x)*((1+L*x)**2+L**2*y*y))
 print('v',S.simplify(v.subs(L,1)**2))
 print('variation',S.factor(v.diff(L).subs(L,1)/v.subs(L,1)))
