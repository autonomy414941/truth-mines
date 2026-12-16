# Codimension two for physical five-site coorbital exceptions

**Draft author candidate.** In the four-dimensional simplex of positive
normalized weights of five coorbital satellites, the set where a physical
five-site stationary point is not complex-isolated lies in a real algebraic
set of dimension at most two. On the family `(1,1,1,r,u)` it lies over
only finitely many positive pairs `(r,u)`, before normalizing. This
shrinks the exceptional five-site obstruction at the one-primary boundary
of six-body finiteness, but does not eliminate it.

The [previous pole reduction](coorbital-five-site-intermediate-pole-obstruction.md)
leaves an all-distinct large pair A and an all-distinct small triplet B.
Normalize the total weight of B; later we also use an unnormalized
parameterization of the special two-parameter family. Put A weights
`(p,p x^2)` with `p,x>0`. Write the leading reciprocal triplet as
`w=(1,v,-(B_1+B_2 v)/B_3)`, and let `t_j=1/sqrt(w_j)` with
independent signs as needed. There are finitely many signed stationary
triplet shapes for each positive B, by the collision-pole argument in the
[generic exceptional-set note](coorbital-five-generic-exceptional-set-addendum.md).

## Mixed phases constrain both the triplet and the pair ratio

The first cross energy is, up to a nonzero common sign,
`D=p sum_j B_j (i ± x^3)t_j`, after absorbing one list of signs into the
t_j. A mixed sign pattern has one phase different from the other two.
Let a,b,c be these phase coefficients. The moment and cross cancellation
give the necessary quartic
```
Q = ((B_1+B_2 v)(B_1^2 a^2 v+B_2^2 b^2)+B_3^3 c^2 v)^2
    -4 B_1^2 B_2^2 a^2 b^2 v(B_1+B_2 v)^2.
```
Indeed eliminate t_3 using the cross sum and square the remaining
linear expression in t_2, with `t_2^2=1/v`.
Set `x=i y` and divide the three phase coefficients by i, leaving
`1±y^3). The necessary stationarity polynomial F comes from the sum of
the squared X terms minus twice the pair products of X in the generic
note. Use common denominator
`v w_3(1-v)^4(1-w_3)^4(v-w_3)^4` for the three X, then square it.
The resulting F has degree at most 22 in v. Clearing B_3 denominators
is harmless in the positive simplex. The y-degree of Q is at most 12.
Consequently `P_B(y)=Res_v(F,Q)` has y-degree at most 264. A nonzero
pure imaginary y requires `P_B(y)=P_B(-y)=0`. At B=(1,1,2) the
[verifier](verify-coorbital-five-exceptional-codimension.py) computes both
degrees as exactly 264 and reciprocal-sign gcd degree zero, for both
mixed sign patterns up to swapping equal labels and global conjugation.
This is a degree-preserving specialization of the resultant of P_B(y)
and P_B(-y), so their common-root projection lies in a proper algebraic
subset of B space. For arbitrary B it suffices to permute labels to the
first pattern; both patterns are useful on the fixed two-equal B family.

For each fixed B and signed stationary shape, a genuinely mixed pattern
allows at most one positive x. If its two signed sums both vanished,
subtracting would force the nonzero term corresponding to the single
phase difference to be zero. The pair scale p is unrestricted here.

## Common phase: the second energy coefficient constrains the pair ratio

In a common phase, D is `p(i±x^3) S` with `S=sum B_j t_j`.
The necessary `S=0` confines B to the proper resultant locus already
witnessed in the generic note. At an allowed shape the constrained
derivative S' is nonzero unless B is all equal. In fact S is homogeneous
of degree -1/2 in w, so S=0 and S'=0 on the projective weighted line imply
its gradient on the full weighted line is zero. Thus the three t_j^3
would be equal. Distinct w_j then give the three distinct cube-root
phases for t_j; their positive weighted sum can be zero only for equal B.
The equal B case was already excluded for arbitrary opposite pair.

Here is the second-coefficient calculation. Write the large coordinates
as `(s^-2,a s^-2)`, with `a_0=-1/x^2`, and use a projective shape
coordinate z for the small triplet with one position fixed and its
reciprocal moment as a transverse coordinate. Let
`α=s^2 T_+`, `β=T_-` be the scaled full moments as in the pole
reduction. Then the pair coordinate and small reciprocal moment move
by `(α-s^2 B_+)/(p x^2)` and `β-s^2 A_-`, respectively.
Here `A_-=p(1-x^4)` and B_+ denotes the unscaled limiting triplet
positive moment. Write `L=V_A'(a_0)/(p x^2)`, with V_A the signed
direct pair potential, and let λ be the transverse reciprocal-moment
derivative of the signed direct triplet potential V_B. The indirect
potential is `-αβ/(2s^2)` plus a constant. Solving the transverse
stationarity equations gives `α=2s^2 λ+O(s^3)`,
`β=2s^2 L+O(s^3)`: divide the variables by s^2 and the two equations
have invertible off-diagonal leading linear part. The reduced energy,
up to an additive constant, is
```
V_B(z) + s D(z) + s^2(2Lλ-L B_+-λ A_-) + O(s^3).
```
The remainders are analytic in s and z; direct cross terms at fixed
leading coordinates have no s^2 term, since factoring the large
coordinate leaves an expansion in s^2 multiplying the leading s.
Projection and changes of α and β start at s^2 and so first affect
that direct cross term at s^3.

If the stationary order of V_B at z_0 is k>=3 (the first nonconstant
term has degree k), stationarity and D'(z_0) nonzero force a leading
nonzero displacement of order `s^(1/(k-1))`. Writing the leading
V_B coefficient as C and the displacement coefficient as c, the
first stationarity balance is `k C c^(k-1)+D'(z_0)=0`. The critical
value then has nonzero coefficient `(1-k) C c^k` at order
`s^(k/(k-1))<s^2`, contradicting constancy. For k=2 the coefficient
of s^2 after imposing stationarity is
```
2Lλ-L B_+-λ A_- - D'(z_0)^2/(2 V_B''(z_0)).
```
For fixed B, signed shape, signs and p, this is a nonzero rational
function of x. In fact A_- grows as O(x^4), L grows as O(x), whereas
the last term has a nonzero x^6 leading coefficient by S' nonzero.
The estimate for L follows by differentiating
`V_A(a)=±p^2 x^2 sqrt(-a)/(1-a)` at `a=-1/x^2`.
Therefore its vanishing leaves only finitely many positive x.

## Dimension and the two-parameter family

The exceptional B locus in either phase has dimension at most one
after normalizing the triple. The signed shapes are a finite
algebraic extension of each admissible fibre. For each B and p
there are only finitely many x. Thus the incidence and its projection
have dimension at most two. The real algebraic closure of this
semialgebraic projection has the same dimension. There are only
finitely many label splits. Outside their union the pole required
by a positive-dimensional physical component is impossible, and the
existing collision and analytic-transfer arguments give the
one-primary neighbourhood result. The larger signed complex fibre
need not be zero-dimensional everywhere outside this smaller bound:
the complex-conjugate test imposes the reality of the positive masses.

For (1,1,1,r,u) the only splits to test are (1,r)|(1,1,u) and its
reverse in r,u; the equal pair and equal triplet are excluded by
previous notes. For mixed phases the exact u=2 specialization shows
that the exceptional u lie in a finite set. For common phases the
earlier u=2 witness does the same. Since p=1 in the raw weight
parameterization and each u leaves finitely many r, their union is
finite. This does not yet exclude all those isolated candidate
pairs. The exact computation and analytic arguments are author
checks, not independent review or Lean formalization.
