"""Exact rational checks of both outgoing quadrupole profiles.

See PolarEndpoint.md, and run with AxialCheck.py in the same directory.
All matrix entries use (dt,dR,R dz,R dphi) at R=1.
"""
import sympy as sy
import AxialCheck as ac
from AxialCheck import s, z, p, q, check, check_matrix

# Coefficients of J00, J01/s, J11, p J22. Rows are powers of s^2,
# columns powers of z^2, and all entries have denominator 80.
electric = (
    ((37,-210,165),(-216,1080,-960),(-45,270,-195),(-10,60,-90)),
    ((-48,0,60),(208,-1200,960),(-12,0,60),(0,0,0)),
    ((65,-90,45),(-12,720,-600),(-159,630,-555),(50,-60,30)),
    ((-50,180,-50),(147,-1350,1515),(-72,720,-840),(-1,-30,55)),
)
magnetic = (
    ((-53,150,15),(144,-720,-600),(-45,-90,255),(10,-60,90)),
    ((78,0,-150),(-396,720,780),(78,0,-390),(0,0,0)),
    ((25,150,-135),(-18,-720,690),(477,-90,-1275),(-100,-60,480)),
    ((10,0,-50),(-27,-90,285),(-84,540,-480),(29,-210,205)),
)


def second(table):
    def polynomial(block):
        return sum(q(c,80)*s**(2*i)*z**(2*j) for i,row in enumerate(block)
                   for j,c in enumerate(row))
    a,b,c,d = map(polynomial, table)
    J = sy.diag(a,c,d/p,p*d)
    J[0,1] = J[1,0] = s*b
    return J


def polar():
    P = sy.legendre(2,z)
    d = s*(s**2-3)*P
    a = s*(s**2+3)*P
    H = sy.diag(a,a,d/p,p*d)
    H[0,1] = H[1,0] = -(3*s**2+1)*P
    return H


def cubic_source(H, J):
    old = ac.H
    try:
        ac.H = H
        ric = ac.ricci_coefficients(
            J, [(0,0),(1,0),(0,1),(2,0),(1,1),(3,0)])
        check_matrix(ric[0,0])
        check_matrix(ric[1,0])
        check_matrix(ric[0,1]+ric[2,0])
        return (ric[1,1]+ric[3,0]).applyfunc(sy.factor)
    finally:
        ac.H = old


def d3(u, k):
    return z*(k*u-s*sy.diff(u,s))+p*sy.diff(u,z)


def integral(f, x):
    I = sy.Poly(sy.cancel(f), x).integrate().as_expr()
    return I.subs(x,1)-I.subs(x,-1)


def modes(F, axial):
    F = sy.Poly(sy.cancel(F), s, z)
    tail = sy.S.Zero
    for l in range(1,F.degree(z)+1+int(axial)):
        P = sy.legendre(l,z)
        if axial:
            P = sy.diff(P,z)
            factor = q(2*l+1,2*l*(l+1))*p
        else:
            factor = q(2*l+1,2)
        c = integral(F.as_expr()*factor*P,z)
        w = -integral(c*(1-s*s)*sy.diff(sy.legendre(l,s),s),s)/(2*l*(l+1))
        if w != 0:
            print("mode", l, w)
        tail += w*(P if axial else P-1)
    return sy.factor(-2*tail if axial else -2*tail/p**2)


def verify():
    T = cubic_source(polar(),second(electric))
    a = T[0,0]
    b = z*T[0,1]+p*T[0,2]
    c = z*z*T[1,1]+2*z*p*T[1,2]+p*p*T[2,2]
    F = 2*sy.diff(d3(b,-2),s)-d3(d3(a,-2),-3)-sy.diff(c,s,2)
    Y = modes(F,False)
    check(Y-q(84,143)*p*(z*z-3))
    print("Electric angular zz", Y)

    b = q(8,715)*z*(z*z-1)*(z**4-13*z*z+92)
    check(sy.diff(b,z,3)+4*Y)
    check(sy.diff(b,z).subs(z,0)+q(736,715))
    check(sy.diff(b,z).subs(z,1)-q(256,143))
    print("Electric meridian transport", b)

    T = cubic_source(ac.H,second(magnetic))
    check(T[0,0])
    a = sy.cancel(T[0,3]/p)
    F = sy.diff(d3(a,-2)-z*a,s)-sy.diff((z*T[1,3]+p*T[2,3])/p,s,2)
    M = modes(F,True)
    print("Magnetic angular z-phi", M)
    check(M+p*Y)
    check(integral(p*M,z)-q(256,165))
    print("Independent magnetic moment", integral(p*M,z))


if __name__ == "__main__":
    verify()
