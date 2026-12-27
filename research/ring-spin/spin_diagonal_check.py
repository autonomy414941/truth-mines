"""The radial generator, determinant proof and independent moment comparison."""
from spin_diagonal import *
Q=s.Rational
v=s.symbols('v')
def check(e):
    E=fa(e)
    assert not E,E
# K and the normalization of the angular equation
c=2/(1-n)
check(on(K1)-c*G(x));check(on(K2)+c*G(x))
check(on(H(x,y)).subs(x,-1)-(1-n)*(1+n-l)**2)
check(P.subs(x,-1)-c*G(x).diff(x).subs(x,-1)**2/4)
check(W.subs(x,-1)-2*l*(1-n)/(1+n-l)**2)
check(H0.subs(x,-1)-4*(1+z*z-l)/(1-z*z))
for d in r0,r1:
    a,b=s.fraction(d)
    print("degrees",s.degree(a,x),s.degree(b,x))
check(r0.subs(x,1))
check(r1.subs(x,1)-16*l*(1+l+z*z)**2/((1-z*z)*(1+z*z-l)))
print("Diagonal, axis values and first radial coefficient OK")
# Rational obstruction via the linear polynomial ODE.
a0,a1,a2,d=s.symbols("a0:3 d")
r=a0+a1*x+a2*x**2
eq=s.Poly(2*G(x)*diff(r,x)-diff(G(x),x)*r+4*P,x)
A,b=s.linear_eq_to_matrix(eq.all_coeffs(),[a0,a1,a2])
minor=fa(A.row_join(b).extract([0,1,3,4],[0,1,2,3]).det())
check(minor+16*l**2*(2*l**2+(1+n)**2))
print("Ordinary minor",minor)
r=r+d/(1+z*x)
sub={l:2*z,n:z**2}
eq=s.Poly(ca((2*G(x)*diff(r,x)-diff(G(x),x)*r+4*P).subs(sub)),x)
A,b=s.linear_eq_to_matrix(eq.all_coeffs(),[a0,a1,a2,d])
minor=fa(A.row_join(b).det())
check(minor-1152*z**5*(1-z**2))
print("Extremal determinant",minor)
# Compute the moments directly from the generator by triangular series inversion.
def trunc(e,k=7):
    a,b=s.fraction(ca(e))
    def pol(p):return s.Poly(p,v)
    a,b=map(pol,(a,b));assert b.nth(0)!=0
    c=[]
    for i in range(k+1):
        c.append(fa((a.nth(i)-sum(b.nth(j)*c[i-j] for j in range(1,i+1)))/b.nth(0)))
    return s.Poly(sum(c[i]*v**i for i in range(k+1)),v).as_expr()
def moments(par,z0):
    sub={z:z0,n:z0**2,l:par,x:v-1}
    a,b=map(lambda u:fa(u.subs(sub)),(G(x),P))
    aa=s.Poly(a,v);bb=s.Poly(b,v)
    D=[]
    for k in range(8):
        D.append(fa((-4*bb.nth(k)-sum((2*j-(k+1-j))*D[j]*aa.nth(k+1-j)
           for j in range(k)))/((2*k-1)*aa.nth(1))))
    D=sum(w*v**i for i,w in enumerate(D))
    w=trunc(c.subs(sub)*a/D**2)
    denom=trunc(D*w)
    def invert(g):
        h=trunc(g)
        h=s.Poly(h,v)
        assert h.nth(0)==h.nth(1)==0
        ans=[]
        for k in range(2,6):
            row=s.Poly(trunc(denom*trunc(w**(k-1))),v)
            ans.append(fa(h.nth(k)/row.nth(k)))
            h-=row*ans[-1]
        return ans
    return invert(H0.subs(sub)-D),invert(B0.subs(sub))
for sign in (1,-1):
    U,V=moments(Q(13,18),Q(sign,3))
    if sign==1:
        assert U[:2]==[Q(15145,196),-Q(77350793,27440)]
        assert V[:2]==[Q(34749,392),-Q(138127275,43904)]
    else:
        assert U[:2]==[Q(694681,3136),-Q(1902036019,219520)]
        assert V[:2]==[Q(1393821,6272),-Q(6094005489,702464)]
    print("PS, signed root",sign,U,V)
U,V=moments(Q(1,2),0)
k2=Q(2,5)
assert [U[0]*k2**2,U[1]*k2**3,V[0]*k2**2,V[1]*k2**3]==[Q(208,25),-Q(59008,625),Q(216,25),-Q(12096,125)]
print("ER, PS normalization",U,V)
print("The radial generator agrees with independent finite jets OK")
