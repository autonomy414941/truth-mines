# Faddeev residue theory

The native rational-function field admits the Faddeev decomposition of
its Brauer group over a perfect constant field. We use Mathlib's
`RatFunc`, the existing Brauer group and scalar extension, and the
actual continuous cohomology of Krull-topological Galois groups.

The source is Gille and Szamuely, *Central Simple Algebras and Galois
Cohomology*, first edition, Theorem 6.4.5 (Faddeev's sequence) and
Corollary 6.4.6 (projective formulation).

The construction is by genuine constant extension to algebraically
closed constants:

* `ConstantGalois` and `ConstantGaloisStages`: the Galois group and
  its finite fixed-field stages commute with adjoining a rational
  indeterminate, including the actual field maps.
* `Divisor`, `DivisorGalois`, `ClosedPointDivisors` and
  `ClosedPointCohomology`: the multiplicative units split by
  leading coefficient and the geometric orders of linear factors.
  Finite cochain support follows from compactness; hence all closed
  points occur in the cohomology direct sum, not just a fixed finite
  subset.
* `ClosedPointShapiro` and `ClosedPointFields`: the permutation
  representation at a closed point is the genuine coinduced module
  of the open stabilizer. Its H² over the integers equals H¹ with
  rational-circle coefficients by the connecting isomorphism. The
  stabilizer is Krull-isomorphic to the Galois group over the actual
  embedded residue field; the latter is K-algebra-isomorphic to
  K[X]/(p) for the corresponding monic irreducible p.
* `ConstantBrauerNaturality`: the relative comparison is natural
  for scalar extension to the rational function field. At each
  finite stage this is the actual crossed-product algebra
  base-change equivalence. Every continuous class comes from a
  finite quotient.
* `FaddeevDecomposition`: Tsen's theorem makes the relative kernel
  the entire Brauer group over algebraically closed constants.
  The first summand is exactly Brauer scalar extension; the residue
  coordinates are the genuine valuation maps on continuous
  cohomology, through Shapiro and the rational-circle connecting map.

The projective description uses the usual integer order at infinity,
the negative rational-function degree. Its H² class is the negative
sum of the actual finite corestrictions. The projective image is
therefore the zero-sum condition in integer H², with the finite
character groups identified by the connecting maps.

## Headline declarations

* `perfectFieldAffineFaddeevEquiv`, `perfectFieldAffineFaddeev_exact`
  and `perfectFieldAffineFaddeev_baseChange`: the split affine
  sequence and its genuine first map.
* `perfectFieldFaddeevResidueFieldEquiv`: each character summand
  written directly over its embedded residue field.
* `finiteDivisorResidueEquiv_component`: the actual native
  valuation/restriction/connecting formula for each finite residue.
* `orderInfinityRepMap_apply`, `infinityFaddeevIntegerResidue_sum`:
  the actual valuation at infinity and integer cohomology transfer
  identity.
* `projectiveFaddeevInteger_exact` and
  `perfectFieldProjectiveFaddeev_exact`: the projective exact
  sequence in integer and character realizations. The total
  character transfer is computed by the canonical connecting
  comparisons with the actual integer H² corestrictions; equality
  to an independently defined degree-one corestriction implementation
  is not used or claimed.

All claims concern perfect constant fields, not arbitrary imperfect
fields or general curves.

### Rational-function maps and degrees

* [CoefficientMap](CoefficientMap.lean) is the shared actual
  coefficient transport on Mathlib's rational function fields
  (`coefficientMap`, including polynomial, constant and composition
  laws). The established constant-extension theory reexports this API.
* [NormalizedPair](NormalizedPair.lean) identifies the numerator and
  monic denominator of any actual rational function from its coprime
  normalized presentation.
* [Substitution](Substitution.lean) substitutes a nonconstant rational
  function by the genuine field homomorphism through the simple
  intermediate field; the degree of composition is multiplicative
  by the intermediate-field tower formula.
