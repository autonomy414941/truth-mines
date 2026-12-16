#!/usr/bin/env python3
"""Exact coorbital pole exclusions for weights (1, 1, 1, r, r)."""
def mixed():
    import sympy as S
    from sympy.polys.rings import ring
    from sympy.polys.domains import ZZ
    import itertools
    R,y=ring('y',ZZ)
    T,v=ring('v',R)
    r=-y*y
    # Common denominator: v*(1-v)^4*(1+v)*(r+1+v)^4*(1+(r+1)*v)^4
    x1=(1+v)**3*(r+1+v)**4*(1+(r+1)*v)**4
    x2=-v*r**3*(r-1-v)**2*(1-v)**4*(1+(r+1)*v)**4
    x3=-r**3*((r-1)*v-1)**2*(1-v)**4*(r+1+v)**4
    F=sum(z*z for z in (x1,x2,x3))-2*(x1*x2+x2*x3+x1*x3)
    for signs, expected in [((1,1,-1),y**72), ((1,-1,1),y**72*(y*y-1)**8*(y**4+y*y+1)**4)]:
     a,b,c=(1+s*y**3 for s in signs)
     Q=((v+1)*(a*a*v+b*b)+r**3*c*c*v)**2-4*a*a*b*b*v*(v+1)**2
     print('deg',F.degree(),Q.degree())
     U=F.prem(Q)
     print('remainder',U.degree())
     # Normalize coefficient content using nonzero leading coefficient of the quartic.
     L=Q.LC
     G=U.coeff(v**0)
     for j in range(1,U.degree()+1): G=G.gcd(U.coeff(v**j))
     G=G.gcd(L**(F.degree()+1)); U0=U; U=U.quo_ground(G)
     assert U*G==U0
     # Every prem is L^k times its multiplication column in the quotient.
     A=[(U*v**k).prem(Q) for k in range(4)]
     P=R.zero
     for perm in itertools.permutations(range(4)):
      m=R.one
      for k,j in enumerate(perm): m*=A[k].coeff(v**j)
      P+=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))*m
     print('degree result',P.degree())
     K=P.gcd(R.from_dict({m:c*(-1)**m[0] for m,c in P.items()}))
     print('degree gcd',K.degree())
     assert K.primitive()[1] == expected
     print('mixed phase gcd verified:', signs)
def common():
    import sympy as S
    r,v,q=S.symbols('r v q'); w=(1,v,-(1+v)/r)
    X=[(w[i]+w[j])**2/(w[i]*w[j]*(w[i]-w[j])**4) for i,j in [(0,1),(0,2),(1,2)]]
    F=S.Poly(S.factor(S.together(sum(x*x for x in X)-2*sum(X[i]*X[j] for i,j in [(0,1),(0,2),(1,2)])).as_numer_denom()[0]),v)
    N=F.degree(); assert N==22 and all(F.nth(i)==F.nth(N-i) for i in range(N+1))
    P,C,D=F.nth(N//2),S.Integer(2),q-2
    for i in range(1,N//2+1): P+=F.nth(N//2+i)*D; C,D=D,(q-2)*D-C
    Q=q*q+(2*r**3-4)*q+r**6
    U=S.Poly(S.rem(P,Q,q),q)
    assert S.expand(S.gcd(U.nth(0),U.nth(1))-(r-1)*(r+2))==0
    R=S.factor_list(S.resultant(U.as_expr(),Q,q))
    L=S.Rational(9627678,10**7); H=S.Rational(9627679,10**7)
    large=[(S.Poly(g,r),k) for g,k in R[1] if S.degree(g,r)>1]
    assert sorted((g.degree(),k,g.count_roots(0,1)) for g,k in large)==[(14,1,0),(17,1,1),(34,1,0)]
    assert all(S.Poly(g,r).eval(0)*S.Poly(g,r).eval(1)==0 or S.Poly(g,r).count_roots(0,1)==0 for g,k in R[1] if S.degree(g,r)==1)
    assert all(not (0 < next(iter(S.roots(g,r))) < 1) for g,k in R[1] if S.degree(g,r)==1)
    assert next(g for g,k in large if g.degree()==17).count_roots(L,H)==1
    for g in (U.nth(1),U.nth(0)+U.nth(1)):
     p=S.Poly(g,r)
     assert p.count_roots(L,H)==0 and p.eval(L)>0
    assert S.Rational(96,100)<L<H<S.Rational(963,1000)
    assert 1-L**3 < S.Rational(34,100)**2 and 1-H**3 > S.Rational(32,100)**2
    assert (1-S.Rational(34,100))**2>S.Rational(43,100)
    assert (1-S.Rational(32,100))**2<S.Rational(49,100)
    Elim=S.Rational(3,2)+S.Rational(97,100)**2+S.Rational(97,200)+S.Rational(5,9)+S.Rational(4,3)*S.Rational(97,100)
    assert Elim<S.Rational(478,100)
    lo=S.Rational(96,100)
    assert S.Rational(3,2)+3*lo+lo*lo/2>S.Rational(484,100)
    print('common-phase critical-value exclusion verified')
if __name__ == "__main__":
    common()
    mixed()
