# symbolic check of the exact phase equation in (tau,X,W) with growth exponent beta = 1-eps
import sympy as sp
tau,X,x,y,a,ep=sp.symbols('tau X x y alpha epsilon',positive=True)
l=1+2*a
# 1) metric in the coordinates V=exp(-tau), U=V(X+|W|^2/4), x_perp=V W/2
V=sp.exp(-tau); U=V*(X+(x**2+y**2)/4); xp=V*x/2; yp=V*y/2
t=(U+V)/2; x3=(V-U)/2
co=[tau,X,x,y]; Jm=sp.Matrix([[sp.diff(f,c) for c in co] for f in (t,x3,xp,yp)]); g=sp.simplify(Jm.T*sp.diag(-1,1,1,1)*Jm); print("metric/V^2:",sp.simplify(g/V**2)); gi=sp.simplify(g.inv()*V**2); print("inverse*V^2:",gi); print("det/V^8:",sp.simplify(g.det()/V**8))
# 2) equation for theta = V^eps * phi, phi = -1/eps + Theta
Th=sp.Function('T')(tau,X,x,y); phi=-1/ep+Th; th=V**ep*phi
d=[sp.diff(th,c) for c in co]; N=sum(gi[i,j]*d[i]*d[j] for i in range(4) for j in range(4))/V**2; h2=-N
e=1+sp.diff(Th,tau)-ep*Th; m=-sp.diff(Th,X); v=sp.diff(Th,x)**2+sp.diff(Th,y)**2; H=m*(e-X*m)-v
print("h^2 V^2/4 = V^(2eps) H :",sp.simplify(h2*V**2/4-V**(2*ep)*H))
# full equation: sum_a d_a( sqrt|g| h^(2a) g^ab th_b ) = 0, sqrt|g| = V^4/8 ; expand with h^2 as a symbol: a*N_a*J^a + N*div J
Jv=[V**2*sum(gi[i,j]*d[j] for j in range(4)) for i in range(4)]
eq=a*sum(sp.diff(h2,co[i])*Jv[i] for i in range(4))+h2*sum(sp.diff(Jv[i],co[i]) for i in range(4))
yy=e-2*X*m; et=sp.diff(Th,tau,2)-ep*sp.diff(Th,tau); mX=sp.diff(m,X); mt=sp.diff(m,tau)
gT=[sp.diff(Th,x),sp.diff(Th,y)]; P1=sum(gT[i]*sp.diff(Th,tau,c) for i,c in enumerate((x,y))); Nn=sum(gT[i]*sp.diff(m,c) for i,c in enumerate((x,y)))
Q=sum(gT[i]*gT[j]*sp.diff(Th,ci,cj) for i,ci in enumerate((x,y)) for j,cj in enumerate((x,y))); L=sp.diff(Th,x,2)+sp.diff(Th,y,2)
E=(a*yy**2-2*X*H)*mX-2*(H+a*m*yy)*mt-a*m**2*et+4*a*m*P1+4*a*yy*Nn-4*a*Q+2*H*L+(-2*a+2*ep*(1+a))*H*m+a*(ep-1)*yy*m**2-2*a*ep*m*v
# test on a polynomial with random coefficients at a random point
import random
random.seed(1); mon=[tau**i*X**j*x**k*y**n for i in range(3) for j in range(3) for k in range(3) for n in range(3) if i+j+k+n<=3 and i+j+k+n>0]
for trial in range(3):
    f=sum(sp.Rational(random.randint(-9,9),17)*q for q in mon); pt={tau:sp.Rational(1,3),X:sp.Rational(7,5),x:sp.Rational(2,7),y:sp.Rational(-3,11),a:sp.Rational(1,3) if trial<2 else sp.Rational(1,5),ep:sp.Rational(1,7)}
    A=sp.N(eq.subs(Th,f).doit().subs(pt),30); Bv=sp.N(E.subs(Th,f).doit().subs(pt),30); fac=sp.N(((V**(3*ep)*4*2/V**2*V**2)).subs(pt),30); print("ratio eq/E (should be the same function of tau only):",sp.N(A/Bv,15), "ratio/V^(3eps):",sp.N(A/Bv/(V**(3*ep)).subs(pt),15))
