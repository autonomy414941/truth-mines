# Finite splitting fields and Brauer representatives

For any finite field extension L/K and any native central simple
K-algebra A, L splits A if and only if there is a representative B of
its native Brauer class such that B contains L and dim_K(B)=[L:K]^2.
Neither separability nor characteristic zero is assumed. Splitting is
also exactly the vanishing of the native class after base change.
For a finite-dimensional division algebra, the degree of every finite
splitting field is divisible by the degree of the division algebra.

Main results, under `TruthMines.Core.Algebra.BrauerGroup`:

* `StableSplitting.lean`: a genuine nonzero matrix stabilization which
  is split implies the original simple algebra is split. The actual
  first matrix-unit corner in a scalar matrix algebra is the full
  endomorphism algebra of the image of its associated idempotent.
  Thus `brauerClass_eq_one_iff_split` applies to the native quotient.
* `MaximalFieldSplitting.lean`: `split_of_embedded_full_degree` uses
  right multiplication by the embedded field to make the algebra an
  actual vector space over that field. The left action after scalar
  extension is injective by simplicity and surjective by the dimension
  formula; this gives a matrix splitting.
* `SplittingClass.lean`: `brauerBaseChange_eq_one_iff_split`,
  `split_iff_brauerEquivalent` and the reverse implication of the
  representative criterion.
* `SplitRepresentation.lean`: restrict the standard module of the
  actual split matrix representation to the ground field. The
  original algebra and field act by commuting endomorphisms.
* `SplittingRepresentative.lean`: take the opposite of the
  centralizer of A in this endomorphism algebra. The double centralizer
  dimension formula gives degree [L:K], and the genuine tensor
  decomposition gives the inverse-class relation. The scalar-field
  action is an actual embedded L in the opposite representative.
  `finite_splitting_iff_embedded_representative` and
  `relative_brauerClass_iff_embedded_representative` give both directions.
* `SplittingDegree.lean`: `splittingField_degree_dvd` makes the split
  representation into an actual module over the division algebra; the
  tower dimension formula yields the divisibility.

References: Stacks Project [Definition 11.8.1 and Theorem 11.8.2
(074Z)](https://stacks.math.columbia.edu/tag/074Z),
[Lemma 11.8.4 (0751)](https://stacks.math.columbia.edu/tag/0751).

This package uses the native Mathlib `CSA`, `IsBrauerEquivalent`,
`BrauerGroup`, existing Core scalar-extension and group operations,
actual tensor products and centralizer decomposition. It does not
assert the later Galois-cohomological identification of Brauer groups.
