# First Chern cap on quasi-projective schemes

Import `TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChowCap`.
The input is a genuine rank-one scheme-module sheaf, and the output of
`quasiProjectiveChowCap` in degree k is an additive map from the native
integral Chow group in degree k+1 to that in degree k.

**Scope.** This is the quasi-projective, arbitrary-field case of the
[Stacks Project, Lemma 42.28.2 (02TI)](https://stacks.math.columbia.edu/tag/02TI).
Any locally closed immersion into a projective spectrum suffices; it need
not be affine. The construction `affineNeighborhoodChowCap` also works on
every AF-scheme (every finite set has an affine neighborhood), including
schemes affine over a projective spectrum. The ambient scheme is Noetherian and locally of
finite type over the field. It need not be smooth, reduced, irreducible, or
equidimensional. `projectiveChowCap_presentation_independent` shows that
the chosen projective presentation does not affect the map. This is not a
construction of the full internal intersection product or a proof of a
standard conjecture.

**Representatives.** On a point cycle we restrict the actual sheaf to its
reduced integral point closure, take its first divisor class and push it
forward. The integer-linear extension agrees with
`quasiProjectiveChowCap_mk`. On a fundamental cycle, generic stalk lengths are
retained, including for nonreduced schemes. The representative has the
local coefficient length(cokernel) minus length(kernel) at a codimension-one
point (`fundamentalSectionIntersection_at_point`); replacing this by a
quotient length alone would be incorrect in the presence of embedded primes.

**Descent.** A finite set in an open of a projective spectrum lies on a single
standard affine inside that open even over a finite field. There one can move a Cartier
representative off the *full* height-one nonunit locus of the other
divisor. This is stronger than simply avoiding nonzero Weil
coefficients at nonnormal points. For properly meeting representatives,
`properWeilProduct_comm` proves equality of actual intersection cycles:
at each codimension-two point, the terms are computed on the true stalk
and the integral closed component. This elementary proper-position
argument does not assert the unrestricted tame-symbol formula for
shared components. Principal divisors have zero cap on every integral
closed subscheme, and compatibility with closed pushforward kills every
defining Chow relation.
