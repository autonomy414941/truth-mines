"""Exact candidate list for the three finite signed radii at an isosceles pole."""
from sympy import I, QQ, Poly, expand, gcd, sqrt, symbols
d=symbols("d",real=True)
eta=(-1+I*sqrt(3))/2
for i in range(3):
    for j in range(3):
        alpha,beta=expand(eta**i),expand(eta**j)
        C=2-d;S=1+alpha-d;P=1+alpha-beta*d
        expr=expand(C*S*P-S*S-P*P-alpha*(C*C-4))
        A,B=expr.as_real_imag()
        g=Poly(gcd(A,expand(B/sqrt(3))),d,domain=QQ).monic()
        while g.eval(0)==0:g=g.exquo(Poly(d,d,domain=QQ))
        expected=d-3 if i==j==0 else d*d-3*d-3 if i==j else 1
        assert g==Poly(expected,d,domain=QQ)
print("regular noncollinear isosceles candidates: real equilateral or common nontrivial cube phase")
