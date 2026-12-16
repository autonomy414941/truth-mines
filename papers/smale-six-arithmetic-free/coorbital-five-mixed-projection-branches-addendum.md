# No physical mixed-phase candidate is a projection branch point

**Draft author candidate.** Normalize the three signed square roots
at a physical mixed-phase candidate to `(1,T,U)`, choosing the
largest-modulus root as the first (so `|T|,|U|<=1`). After the usual
choice of square-root signs the stationary equation P(T,U)=0 is
locally a regular holomorphic graph U(T). More precisely, the necessary positive-mass and mixed phase conditions
exclude entire small T-neighbourhoods of the nontrivial discriminant
roots. The few remaining projection branch points are inadmissible. This makes a
two-real-dimensional stationary-curve search possible without
following a physical candidate through ramification. The finite
candidate set itself has not been enumerated or eliminated.

## Projection polynomial

After clearing the three squared-difference denominators the
stationary equation is one of the four equations from the
[common-phase finite note](coorbital-five-common-phase-finite-addendum.md).
Flipping the signs of T and U multiplies pairs of edge terms by -1;
up to the irrelevant common sign this reduces all four cases to
the all-plus polynomial
```
P=(1+T^2)T^3(1-U^2)^2(T^2-U^2)^2
  +(1+U^2)U^3(1-T^2)^2(T^2-U^2)^2
  +(T^2+U^2)T^3 U^3(1-T^2)^2(1-U^2)^2.
```
These sign changes leave the reciprocals and the triplet weights
unchanged. In the cross cancellation one must therefore allow both
relative signs of the two matching phase terms and all three
choices of the minority-phase label.

The [exact verifier](verify-coorbital-mixed-projection-branches.py)
computes the degree-9 U discriminant, of degree 139 in T. Apart from
a constant it is
```
T^45 (T-1)^28 (T+1)^24 (T^2+1)^2 F_38(T).
```
The polynomial F_38 is squarefree. The roots 0 and ±1 are outside
the nonzero, distinct-reciprocal chart. At T=±i the exact specialized
gcd of P and P_U is U^2, so the only repeated root is likewise
outside the chart. For completeness the gcd of the two coordinate
resultants has only factors T, T±1; in particular the stationary
curve itself has no singular points in this chart. The leading
coefficient in U, `(1-T^2)^2(1+T^3)`, also shows which T
require a reciprocal U chart when covering nonphysical roots near
infinity. Its remaining roots do not represent finite multiple
roots.

## Certified branch checks

The [interval verifier](verify-coorbital-mixed-projection-branches.js)
encloses all 38 F_38 roots in disjoint radius-10^-8 disks by
Rouché's theorem, using a dominant linear Taylor term at each centre.
It keeps every enclosure that can intersect |T|<=1. Over the whole
rectangular enclosure of each retained disk, it also encloses
the entire degree-nine P fibre. Repeated roots are covered by a
single disk with a dominant quadratic term, and far roots are covered
in the reciprocal U coordinate. The count and disjointness are
verified, including between the two charts (a common point would
have U times its reciprocal equal to 1). The degree count treats
the two coordinate charts on the projective U line. Numerical root
seeds are proposals only; the Rouché checks certify completeness.

For each of the 176 resulting U enclosures, one of the following
uniform exclusions holds:
* 28 have |U|>1.
* 124 cannot carry positive triplet weights.
* 24 cannot satisfy any signed mixed-phase amplitude condition.

For the weight and amplitude tests let `v=T^-2,w=U^-2`. The reciprocal moment
with real weights reconstructs a weight vector proportional to
`(Im(v conj(w)), Im(w), -Im(v))`. Degeneracy of this real
linear solve at a positive solution makes the reciprocal shape
projectively real, already excluded by the conjugation argument.
The sign test thus rejects when the three entries cannot all have
the same sign. In the amplitude test use this same unnormalized
vector B: if label k is the minority phase, a unit phase ratio
requires `|B_i t_i ± B_j t_j|^2=B_k^2 |t_k|^2`,
for the other labels i,j and at least one sign. Scale cancels,
so a uniform sign for each of the six differences excludes the point.
No small denominator in the weights is needed for these checks.

The same verifier excludes a box of radius 10^-8 in each real component
around both leading-coefficient drops T=exp(±i pi/3). It uses eight
finite U disks and one reciprocal disk about infinity. Around T=±1 it
excludes boxes of radius 10^-6 by two multiplicity-four disks about
U=±1 and one reciprocal disk about infinity. In the two finite collision
disks both reciprocal real parts are positive, incompatible with a
positive reciprocal moment. At T=±i the earlier exact gcd removes the
only ramification (U=0), so the finite physical branches there do not
require a branch change.

Hence no physical mixed candidate can ramify in the T projection.
Combined with the previous explicit compactification this allows
validated root continuation and a two-dimensional search on
physical branches; one must still complete that search or use
an exact elimination of its finite solution set. The interval
and algebraic checks are author checks, not independent review
or Lean formalization.
