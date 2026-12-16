# All two-equal small-triplet poles are excluded

**Draft author candidate.** No physical five-site coorbital curve has a
2+3 pole whose small triplet has two equal weights. This excludes the
remaining mixed phases in (1,1,1,r,u), for all r,u>0, and completes the
one-primary six-body boundary in a neighbourhood of every normalized
weight vector of this family. It does not eliminate exceptional curves
with three distinct weights on the small side or treat six positive
masses away from the boundary.

The [conjugation note](coorbital-five-conjugation-and-cubic-addendum.md)
excludes conjugation-equivariant limiting triplets, including all
projectively real ones. Write the small triplet weights as (1,1,u)
after a common scaling and the reciprocal coordinates as
`w=(1,v,-(1+v)/u)`. Put `q=(v+1)^2/v`. Real q would make v
either real or of modulus one, giving the preceding excluded
conjugation case. Thus q is nonreal. The triplet direct signed potential
V_B has to be real: the full critical value is constant and real
on a curve through a physical point, and in the pole limit the
other contributions are real (the pair direct energy has limiting
ratio a_0<0, and the total scaled moment product tends to zero).

## A rational formula for the square of the triplet critical value

Let e_i be the three signed direct edge terms in V_B, and use prime
for the derivative in v at fixed u. Let `R_i=e_i/e_i'` be the inverse
logarithmic derivative, a rational function of w independent of its
local square-root sign. These denominators are nonzero in the
nonreal-q chart: the potentially vanishing factors other than excluded
collisions and zero positions are `v+1`, `u-v-1` and
`(u-1)v-1`, all having only real zeros for positive real u.
Let `X_i=(w_j+w_k)^2/[w_j w_k (w_j-w_k)^4]` for the respective edge.
As in the stationarity calculation, `(e_i')^2=-X_i/4`. The common
factor is -1/4 because B_1B_2=1 and the weighted Wronskians have
absolute sign 1. At a stationary shape `sum e_i'=0`, thus
`2e_i'e_j'=-(X_k-X_i-X_j)/4`. Consequently
```
V_B^2 = -(sum_i R_i^2 X_i + sum_(i<j) R_i R_j (X_k-X_i-X_j))/4.
```
Both the sign-free stationary polynomial and this square can be
written in q using the involution v↔1/v swapping the equal labels.
The exact verifier explicitly constructs the stationary polynomial
F(q,u) and the square `N(q,u)/D(q,u)` by the reciprocal-polynomial
recurrence; F has q-degree 11. The denominator of the latter reduces
up to constant to
`(q-4)^2((u-1)q-u^2)((u+1)q+u^2)^4`.
Thus it is nonzero on the nonreal q chart.

## Two exact discriminant intervals and a sign test

Eliminate q to get the primitive polynomial H(u,E) from
`Res_q(F,N-E D)`. When q is nonreal and `E=V_B^2` is real,
both q and its distinct conjugate contribute that E, so E is a
multiple root of H(u,E) for the fixed positive u. One can see the
multiplicity without a leading-coefficient assumption: the Sylvester
matrix at E has corank at least two by evaluation at the two
distinct common roots, so its determinant vanishes to order at least
two in E. The removed u-only content has no positive zero.

The [exact verifier](verify-coorbital-five-two-equal-critical-values.py)
reconstructs the degree-11 E polynomial by integer interpolation
at 0 through 11, and factors its discriminant of degree 564 in u.
Besides u=1 (excluded by the equal-triplet argument), exact positive
root isolation leaves only two parameters, in small rational
intervals around 0.538081741263 and 3.485399942419. On both intervals
the verifier applies Rouché's theorem with exact rational bounds
on the Taylor coefficients of H about rational complex disk centres.
It proves that nine pairwise disjoint disks each contain exactly
one root and the remaining disjoint disk contains exactly two.
That two-root disk lies strictly in the negative real half-plane
in each interval, around -0.08014633 and -0.30120591 respectively.
The disk tests are uniform in u across each isolating interval:
a rational derivative bound controls the changes of the coefficient
polynomials from the rational centre of the interval. Thus any
real repeated E is strictly negative. It cannot be the square of the
real V_B required by a physical component. This excludes the pole.

For five weights (1,1,1,r,u), pair choices either have equal weights
or leave at least two equal small triplet weights. The preceding
result and the existing equal-pair exclusion therefore leave no
possible pole. Physical isolation follows by the same projective
pole and small-satellite transfer arguments as in the previous
notes. The discriminant, isolation and disk bounds use exact
arithmetic; the analytic reduction and code are author checks,
not an independent review or Lean formalization.
