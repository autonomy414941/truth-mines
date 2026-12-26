# Finite Galois relative Brauer group and second cohomology

The main declaration is
`TruthMines.Core.Algebra.BrauerGroup.relativeBrauerH2Equiv` in
`RelativeCohomology.lean`. For every finite Galois extension of fields
`L/K` in the given universe it is a multiplicative equivalence
between the multiplicative form of the native second group cohomology
of the Galois representation on `Lˣ` and the actual subgroup
`(brauerBaseChange (K := K) (L := L)).ker` of the Mathlib Brauer
quotient. There is no perfectness, characteristic, cyclicity or
normalization condition beyond the stated finite Galois extension.
The integer scalar ring of the already existing `factorRep` is
universe-lifted, not a replacement cohomology theory.

Source: A. W. Knapp, *Advanced Algebra*, digital second edition,
[Chapter III §3, Corollary 3.13 and Theorem 3.14, pp. 140–142](https://www.math.stonybrook.edu/~aknapp/download/a2-alg-clickable.pdf#page=170).
The construction and full group structure are formalized, not just a
bijection of marked crossed products.

## Mathematical construction

* `FixedDegree.lean`: equal-degree Brauer-equivalent central simple
  algebras are actually isomorphic. Align the first matrix-unit
  idempotents of equal matrix stabilizations by Skolem--Noether and
  restrict to their corners.
* `CentralSimple/GaloisHomogeneousBasis.lean` and
  `GaloisFactorSet.lean`: choose implementing units by Skolem--Noether.
  Each multiplicative defect belongs to the actual self-centralizing
  full-degree Galois field. Associativity gives the native cocycle
  identity. The genuine Galois tensor splitting separates the
  homogeneous components and proves linear independence; the square
  dimension makes the coordinate map surjective.
* `CentralSimple/GaloisCrossedRepresentative.lean`:
  `exists_crossedProduct_equiv` recovers the actual ambient algebra
  from these components and their multiplication, identifying the
  embedded fields.
* `CentralSimple/CrossedTensorDiagonal.lean`,
  `CrossedTensorCorner.lean` and `CrossedTensorProduct.lean`:
  the actual embedded tensor of the two Galois fields supplies
  orthogonal idempotents summing to one. The two simultaneous
  implementing units preserve the identity corner, on which their
  factor sets multiply. The first-factor units transport this corner
  to all other idempotents. The block map from the matrix algebra
  over the crossed product of the sum cocycle preserves
  multiplication and one; simplicity and equality of dimensions
  yield `tensorProductEquiv` over the original ground field.
* `RelativeCrossedClass.lean`: the existing full-degree representative
  theorem proves splitting-class membership. Skolem--Noether removes
  the marking in the existing cohomology classification, and
  fixed-degree uniqueness passes from algebra isomorphism to Brauer
  equality. The tensor-product equivalence proves the actual product
  rule.
* `RelativeCohomology.lean`: every class in the true kernel has a
  full-degree embedded representative by the existing relative Brauer
  representative theorem. Its crossed-product presentation gives
  surjectivity. Class equality gives injectivity. The product rule
  proves that the resulting bijection is a group isomorphism.
  `relativeBrauerH2Equiv_π` identifies the equivalence on actual
  cocycles.

## Existing foundations and scope

The proof directly uses the native `CSA`, `BrauerGroup`,
`brauerBaseChange`, `H2`, `H2π`, existing `factorRep` and
crossed-product modules, Skolem--Noether, the actual double
centralizer theorem, and the finite splitting-field representative
theorem. It adds the classification and product map rather than a
second Brauer quotient or cohomology computation. The Galois
splitting map is the existing `TensorNorm.splitEquiv`.

Comparison against the existing Core and Mathlib APIs includes the
relative finite-stage cohomology direct-limit construction in
`EllipticArithmetic/Cohomology/BrauerDirectLimit.lean`, which
identifies a direct limit of cohomology groups with continuous
cohomology but does not identify each stage with the kernel on
central-simple-algebra classes. The existing crossed-product chapter
explicitly leaves the full relative group equivalence as a follow-up.
No claim of first-ever formalization is made.

This module's theorem is finite. The separate [absolute comparison](AbsoluteCohomology.md)
proves compatibility with actual inflation along finite Galois
towers and identifies the Brauer group with native continuous
absolute Galois cohomology over any field.
