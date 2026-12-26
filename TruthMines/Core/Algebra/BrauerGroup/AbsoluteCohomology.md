# The Brauer group and continuous absolute Galois cohomology

Main declaration:
`TruthMines.Core.Algebra.BrauerGroup.absoluteBrauerH2Equiv`
in `AbsoluteCohomology.lean`.

The [Stacks Project, Theorem 59.61.6 (03R7)](https://stacks.math.columbia.edu/tag/03R7)
identifies the Brauer group of a field with second Galois cohomology
of its separable closure's multiplicative group. Here the comparison
is implemented through the inverse of the classical crossed-product
map, using the convention for factor sets established in the finite
relative Brauer isomorphism. The actual Mathlib Brauer quotient is
identified with the multiplicative form of native continuous second
group cohomology. This works over every field in the given universe:
the extension is `SeparableClosure K`, not an algebraic closure with
a characteristic-zero assumption. The Galois action is continuous
for the Krull topology and discrete coefficient units; the scalar
ring is the universe-lifted integers.

## Finite tower compatibility

The finite-relative comparison is already established in
`RelativeCohomology.lean`. Its compatibility with enlarging the
splitting field is required before taking the absolute limit.
For every tower of finite Galois extensions K ⊂ L ⊂ M:

* `CrossedProductInflation.lean` implements actual native cohomology
  inflation with the field inclusion and Galois restriction.
* `GaloisTowerCoordinates.lean` proves the twisted multiplication
  and multiplication-matrix covariance for the semilinear Galois
  matrices of the upper field in a lower-field basis. The existing
  `Algebra.leftMulMatrix` is used, not redefined.
* `CrossedTowerMatrices.lean` maps the upper field into the matrix
  algebra over the old crossed product by those multiplication
  matrices. The semilinear matrices, combined with the actual lower
  homogeneous units, implement the upper-field automorphisms. Their
  multiplicative defect is exactly the inflated factor set; their
  invertibility follows from the products with their inverse-degree
  matrices.
* `RelativeInflation.lean` proves
  `exists_inflatedCrossedMatrixEquiv`: the inflated crossed product
  is genuinely the matrix algebra over the original crossed product
  of size [M:L]. The complete presentation of a full-degree
  embedding is reused with its specified units and factor set.
  In particular `relativeBrauerMap_inflation` identifies the
  induced relative Brauer class with the old class in the genuine
  ground-field Brauer quotient.

This proof uses no restriction to a cyclic tower or normalized
cocycle. See also A. W. Knapp, *Advanced Algebra*, digital second
edition, Chapter III §3, for the finite crossed-product comparison,
and J. S. Milne, *Class Field Theory*, Chapter II Proposition 4.2,
for the continuous cohomology direct-limit theorem already available
in Core.

## The absolute comparison

* `AbsoluteUnitStages.lean` uses the actual Krull Galois
  correspondence for the separable closure. An open normal subgroup
  has a finite Galois fixed field. The actual quotient-to-fixed-field
  group equivalence and linear equivalence of invariant units with
  fixed-field units give `absoluteStageH2Iso`, via Mathlib's ordinary
  group-cohomology isomorphism. Its action on cocycles is explicit.
* `AbsoluteStageNaturality.lean` shows that quotient transition
  equals actual Galois restriction and that the invariant coefficient
  inclusion equals actual field-unit inclusion. It proves naturality
  on native cocycles and then on their cohomology classes. The finite
  relative Brauer classes agree by tower compatibility.
* `AbsoluteCohomology.lean` maps the genuine filtered module direct
  limit of those finite quotient cohomologies to the Brauer group.
  Injectivity follows by representing two classes at a common finite
  stage and applying the finite-relative equivalence there.
  Surjectivity follows from the genuine finite Galois splitting-field
  theorem, which already uses the separable closure for arbitrary
  fields. The existing all-degree native profinite cohomology
  direct-limit equivalence gives the absolute comparison. Its inverse
  agrees with the finite-stage crossed-product map in
  `absoluteBrauerH2Equiv_symm_stage`.

The earlier `EllipticArithmetic/Cohomology/BrauerDirectLimit.lean`
identifies a cohomological finite-stage direct limit with continuous
cohomology in the characteristic-zero algebraic-closure setting. It
does not identify the actual central-simple-algebra Brauer quotient
with continuous cohomology. The present comparison directly reuses
the later generic `ProfiniteCohomologyDirectLimit.lean`, the
finite-relative Brauer theorem, and the finite splitting-field
theorem, without imposing characteristic zero. No claim of
first-ever formalization or a Brauer group comparison for general
schemes is made.
