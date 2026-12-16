# Five coorbital sites: removal of intermediate and repeated extreme coefficients

**Draft reduction.** On a complex curve of the five-site positive-weight coorbital problem, any nonconstant angular ratio has a projective place. At such a place either the largest- and smallest-amplitude groups have sizes 2 and 3 in some order, or both have size 2 and there is one intermediate label, by the extreme group argument in the [four-site note](one-primary-coorbital-four-site-author-addendum.md). Here the intermediate type and repetitions of leading coefficients within the three-label extreme group are excluded. The remaining type has a finite set of candidate leading triple shapes and an explicit extra signed energy test. This does not yet prove complex isolation for five sites.

Use the signed direct potential and the two total moments
```
T_+ = sum_i m_i z_i,   T_- = sum_i m_i/z_i.
```
The indirect term, up to an additive mass-only constant, is exactly -T_+ T_-/2. This factorization is all that is needed for the hierarchical intermediate case. Criticality in the freely varying z ratios and constancy hold on the complex curve, as in the earlier note. The closest comparison for the physical five-satellite angular problem is the symmetry work of Deng, Hampton and Wang, arXiv:2203.00163; this argument imposes no reflection or mass-equality condition but controls only the stated projective places.

## Two extremes of size two and one intermediate label

Write the circle variables as (U,Ua,1,b,c), weights as A_1,A_2,B_1,B_2,M, and take signed local roots r=sqrt(c/U), t=sqrt(1/c) so both r,t vanish. The two balances give a0=-A_1/A_2, b0=-B_2/B_1. Put alpha=T_+/U, beta=T_-:
```
alpha=A_1+A_2 a+M r²+r²t²(B_1+B_2 b),
beta=B_1+B_2/b+M t²+r²t²(A_1+A_2/a).
```
These are analytic local coordinates in a,b for fixed r,t, with invertible limiting Jacobian. The indirect term is -alpha beta/(2r²t²). All direct distances within either extreme pair are analytic and nonzero in the local variables, while the direct energies from the intermediate to the large pair, intermediate to the small pair, and between extreme pairs are respectively r,t,rt times analytic factors (take the signed roots in that chart). Thus stationarity in alpha,beta multiplied by r²t² is a regular normal solve, giving alpha,beta=O(r²t²). In particular a-a0,b-b0=O(r²+t²). The effective potential is analytic at r=t=0 and equals
```
V0 + C_A r + C_B t + terms of total degree at least two,
```
where neither coefficient is zero. Indeed a0,b0 are negative real, so each of the two terms in either coefficient lies on a real or pure imaginary axis relative to the chosen common factor, with nonzero magnitudes and perpendicular phases.

At fixed U variation of c changes r,t by the vector field r d/dr-t d/dt (up to the harmless factor two). Its equation after the normal solve has linear part C_A r-C_B t. The effective potential is constant on the assumed angular curve, necessarily with limiting value V0. If r,t have different orders, their unique lowest-order term in the potential cannot vanish. If the orders coincide, the two linear conditions C_A r+C_B t and C_A r-C_B t cannot both have vanished leading term. This excludes the entire intermediate case, independently of the relative sizes of the five positive weights.

## Two versus three extreme labels

Invert all z variables if necessary, so the larger group in cardinality is the bounded-amplitude triplet B. The large pair A has different leading coefficients, by the extreme group argument. The triplet must have at least two distinct leading coefficients. If it is not all distinct it consists of a pair with equal leading coefficient and an isolated third label. That isolated label's logarithmic torque has bounded direct part (all intratriplet distances there stay nonzero, and the distances to A diverge). Since T_- stays bounded, its indirect term then forces T_+ bounded. Both repeated labels now also have bounded indirect terms. Their unique pair collision gives a divergent direct torque, with all other direct terms at those labels bounded. This is impossible. Thus all leading coefficients within B are distinct.

Write the coordinates as (s^-2,s^-2 a,b_1,b_2,b_3) with b_1=1 and all b_j tending to finite nonzero distinct numbers. Use alpha=s² T_+, beta=T_-, and one local coordinate on the projective line B^-=sum B_j/b_j=0. Both moments can again be eliminated regularly using the s²-multiplied equations: at s=0 the derivatives in a and one b-coordinate are nonzero. The effective energy then has an analytic expansion
```
V_A(a0) + V_B(b) + s D0(b) + O(s²)
```
on that line, where V_B is the signed intratriplet direct potential (no indirect term), and D0 is the leading cross direct term evaluated at a0. Thus the limiting shape b is a critical point of V_B on its signed cover. That cover is finite over the projective line after using w_j=1/b_j, since B^-=0 becomes a linear relation on w. On each nonconstant covering component the direct potential is not constant: at the point w_1=w_2 nonzero, the linear condition makes w_3 a different nonzero value, and only the first pair contributes a pole. Hence there are only finitely many critical points on all these finite-cover components for fixed positive triplet masses.

A further necessary condition is D0=0 at that limiting critical point, even if the point is degenerate. In a nonsingular local line coordinate y at the noncollision limit, if the order of the first nonzero term of V_B(y)-V_B(y0) is k>=2, the stationary row bounds (y-y0)^(k-1) by O(s). Thus the change in V_B is o(s), and constancy forces the order-s coefficient to vanish. Explicitly, choose any square roots t_j=sqrt(b_j), put a0=-A_1/A_2, and allow the individual signs of the six cross distances. Up to a common phase, the equation is
```
i A_1 sum_j B_j sigma_j t_j
 + A_2 sqrt(A_2/A_1) sum_j B_j tau_j t_j = 0,
 sigma_j,tau_j in {+1,-1}.
```
One cannot discard this last necessary condition by a general positivity claim: for example an equal regular triplet with compatible square-root choices has each indicated sum zero for some sign patterns. Deciding the higher expansion on the surviving leading shapes is the next obstruction. No five-site complex-isolation or full one-primary transfer is claimed.

This is an author proof candidate and static check, not independently reviewed or Lean-verified.
