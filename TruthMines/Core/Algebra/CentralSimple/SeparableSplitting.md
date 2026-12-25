# Finite separable and Galois splitting fields

A finite-dimensional central simple algebra over an arbitrary field
has a splitting field that is a finite Galois intermediate field of
its separable closure. The splitting is an actual algebra isomorphism
with a matrix algebra over that intermediate field.

* `SepClosedSplit.lean`: over a separably closed field, a finite central
  division algebra cannot contain a nonscalar element separable over
  the scalar field. The existing Mathlib Jacobson–Noether theorem
  excludes any nonscalar element in such a division algebra.
  Artin–Wedderburn then gives splitting over the separably closed field.
* `FiniteSplittingDescent.lean`: if a matrix algebra splitting exists
  over any algebraic extension L, the inverse images of the standard
  matrix units have finitely many coefficients in a scalar-extended
  basis of A. They generate a finite intermediate field E. The
  descended linear map on standard matrices is multiplicative and
  unital because it agrees, after injection of scalars into L,
  with the original algebra isomorphism. Its injectivity and the
  equality of dimensions prove bijectivity.
* `SeparableSplitting.lean`: apply these results over the actual
  separable closure, take the native finite Galois normal closure
  of E there, and extend the splitting using the adopted
  `matrixBaseChangeEquiv` and native tensor associativity.

## References

* Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
  first edition, [Proposition 2.2.5 (Noether–Köthe), Corollary 2.2.6
  forward implication](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=36).
* Stacks Project, [Section 11.8, Proposition 11.8.5 (finite
  separable splitting) and Lemma 11.8.6, (1) implies (5)](https://stacks.math.columbia.edu/tag/074X).

No perfect-field hypothesis, splitting assumption on the original
algebra, or abstract existence axiom is added. The result supplies
the actual finite Galois field used in subsequent algebraic descent.
