"""Exact algebraic checks in the nonsymmetric fold charts."""

import sympy as s


def need(ok):
    if not ok:
        raise RuntimeError("fold chart invariant failed")


def divby(expr, monomial, axes):
    """Check divisibility and analyticity in all chart scale parameters."""
    quotient = s.cancel(expr/monomial)
    need(s.fraction(quotient)[1].free_symbols.isdisjoint(axes))
    return s.Poly(quotient, *axes).as_expr()


E,Q=s.symbols("eta zeta")
delta=s.symbols("Delta")
a,U,V,W,Z,beta=s.symbols("a U V W Z beta")
coeffs=s.symbols("p2:6")
def psi(x):
    return sum(c*x**k for k,c in enumerate(coeffs,start=2))


def far_chart(axes,D,M,S,frac,sd,st,zd,zt,Dt,Md):
    t_d=psi(sd)+zd
    t_t=psi(st)+zt
    soft=divby(st-sd,D,axes)
    stiff=divby(t_t-t_d,D**2,axes)
    test_stiff=divby(S*(t_t-t_d),D**3*Dt,axes)
    dom_stiff=divby(S*frac*(t_t-t_d),D**3*Md,axes)
    at_zero={k:0 for k in axes}
    need(soft.subs(at_zero)==V)
    need(test_stiff.subs(at_zero)==0 or
         test_stiff.subs(at_zero)==coeffs[0]*V**2)
    need(dom_stiff.subs(at_zero)==0)
    need(divby(S*(st-sd),D**5,axes).subs(at_zero)==V)
    return stiff


D=delta
# The bounded coefficient a is the normalized exterior singleton mass.
far_chart((D,),D,D**4*(1+a),D**4,D**2*beta,D**2*U,D*V,
          D**4*W,D**3*Z,D**3,D**4)
D=E*Q
M=E**4*Q**2
S=D**4
test_scale=E**3*Q**2
need(divby(M,test_scale,(E,Q))==E)
need(divby(D**3,test_scale,(E,Q))==Q)
far_chart((E,Q),D,M,S,E**2*beta,E**2*Q*U,D*V,M*W,
          test_scale*Z,test_scale,M)

# At a vanishing scaled gap, each graph monomial of order >= 2
# has a divided difference carrying t0**2 eta; mutual stiffness
# divided by its normal scale gains a factor t0.
t,H=s.symbols("t0 eta_small")
ds=t*H*V
dt=psi(t*U+ds)-psi(t*U)+t*t*H*Z
divby(dt,t*t*H,(t,H))
check=divby((H**3*t**4)*dt,(t*H)**3*t*t*H,(t,H))
need(divby(check,t,(t,H)).is_polynomial(t,H))

# Pair-weight mean-square identity and vanishing mixed leading term
# for the stiff inner pair.
x,y,v=s.symbols("x y v")
need(s.expand(a*(1-a)**2+(1-a)*a*a-a*(1-a))==0)
need(s.expand(a*x*x+(1-a)*y*y-(a*x+(1-a)*y)**2
              -a*(1-a)*(x-y)**2)==0)
need(s.expand(a*((1-a)*v)*U+(1-a)*(-a*v)*U)==0)

# Fold continuation: critical force row has only the transverse entry.
hh,K,G,A,B=s.symbols("h K G A B")
need(s.expand(s.Matrix([[hh,A,0],[0,G,0],[B,0,2*hh*K]]).det()
              -2*hh*hh*K*G)==0)
print("Nonsymmetric fold charts: analytic divisibility and exact identities verified")
