from sympy import ZZ,Poly,symbols,diff,expand,div
from math import comb
x,y=symbols('x y')
b=1-x
U=(b+1)*(b+8)
V=b**4*(b+17)-x*y**2*U
X=expand(diff(V,x)*U-V*diff(U,x))
Y=expand(diff(V,y)*U)
Z=expand(diff(X,x)*U-2*X*diff(U,x))
W=expand(diff(X,y)*U)
N=expand(diff(Y,y)*U)
B1=expand(3*X**2-4*V*Z)
B2=expand(x*(3*X*Y-4*V*W)-2*U*V*Y)
B3=expand(x**2*(3*Y**2-4*V*N)+4*x*U*V*X+4*U**2*V*(U-V))
A1=expand(x*(X**2-V*Z)-U*V*X)
A2=expand(x*(X*Y-V*W)-U*V*Y)
A3=expand(x**2*(Y**2-V*N)+x*U*V*X+2*U**2*V*(U-V))
def poly(z):
    return Poly(z,x,y,domain=ZZ)
def exact(w,d):
    assert poly(d).LC()==-1
    v,r=div(poly(w),poly(d))
    assert r.is_zero and v.domain==ZZ
    return v
R=exact(B1*B3-B2**2,x**2*V)
D=exact(A1*A3-x*A2**2-x*X**2*U**3*V,x**3*V)
assert expand(B1.subs(x,0))==314928*y**4+2169504*y**2+325296
for tag,F,n,F0 in [('R',R,18,30822446592),('A1',poly(A1),12,361584),('D',D,18,319406976)]:
    assert F.degree(x)==n and F.degree(y)<=4 and F.nth(0,0)==F0
    assert all(j%2==0 for _,j in F.monoms())
    for i in range(n+1):
        for j in range(0,5,2):
            assert (-1)**i*F.nth(i,j)>=0
            assert sum(comb(n-k,i-k)*F.nth(k,j) for k in range(i+1))>=0
    print(tag,n,F0,"OK")
