# Compare the closed formula E with the Euler-Lagrange expression of L=(H^2)^(1+a)/(1+a), weight exp((2a-2)tau)
import sympy as sp
tau,X,W1,W2=sp.symbols('tau X W1 W2',real=True); a=sp.Rational(1,3)
Phi=-sp.Rational(1,6)*sp.log(X+1)+sp.Rational(1,20)*sp.sin(W1-2*tau)*sp.exp(-X)*sp.cos(W2)+sp.Rational(1,30)*sp.cos(2*W1-3*tau)*X
th=tau+Phi; T,P,Y1,Y2=sp.symbols('T P Y1 Y2')
H2=-P*(T+X*P)-Y1**2-Y2**2; L=H2**(1+a)/(1+a)
d={T:sp.diff(th,tau),P:sp.diff(th,X),Y1:sp.diff(th,W1),Y2:sp.diff(th,W2)}
w=sp.exp((2*a-2)*tau); el=0
for v,q in ((tau,T),(X,P),(W1,Y1),(W2,Y2)): el+=sp.diff(w*sp.diff(L,q).subs(d),v)
h2=H2.subs(d); R=-d[P]; D=d[T]-2*X*R; g=[d[Y1],d[Y2]]; W=[W1,W2]
Qd=R**2*sp.diff(th,tau,2)-2*R*D*sp.diff(th,tau,X)+D**2*sp.diff(th,X,2)
Qd+=sum(-4*R*g[i]*sp.diff(th,tau,W[i])+4*D*g[i]*sp.diff(th,X,W[i]) for i in (0,1))
Qd+=sum(4*g[i]*g[j]*sp.diff(th,W[i],W[j]) for i in (0,1) for j in (0,1))
E=a/h2*Qd-2*sp.diff(th,tau,X)-2*X*sp.diff(th,X,2)-2*(sp.diff(th,W1,2)+sp.diff(th,W2,2))+2*a*R+a*R**2*D/h2
for pt in ({tau:.3,X:.7,W1:.4,W2:1.1},{tau:-1.2,X:2.1,W1:2.4,W2:.2}):
    print(sp.N((el/w/h2**a).subs(pt),14), sp.N(E.subs(pt),14), "H2=",sp.N(h2.subs(pt),6))
