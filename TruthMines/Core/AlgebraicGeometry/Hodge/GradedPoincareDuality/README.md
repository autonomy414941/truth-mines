# Graded Poincaré duality algebras

This subtree contains the general mathematical engine already verified in
[Result #1722](https://github.com/tomato414941/truth-mines/pull/1722), relocated
without changing the hypotheses or mathematical conclusions. Elementary
matrix continuity, graded products, positive-semidefinite form kernels
and the orientation quotient lift now use the corresponding Mathlib APIs
directly. The original graded decomposition quotient lift is specialized
inside the decomposition map for the dependent direct sum, avoiding its
monoid/group instance diamond. It depends only on Mathlib.
The original result statement and its explicit non-vacuity witness are still in
[`ConvexMixedHodgeRiemann`](../../../../Results/ConvexMixedHodgeRiemann).

In the namespace `TruthMines.Core.AlgebraicGeometry.Hodge.GradedPoincareDuality`:

* [Definitions](Definitions.lean): `GradedPoincareDualityAlgebra` is an
  internally graded finite-dimensional connected commutative real algebra
  with an orientation and nondegenerate complementary degree pairings.
  The ordinary and mixed Hodge–Riemann properties and mixed Hard
  Lefschetz property are predicates on arbitrary subsets of its degree-one
  piece.
* [Basic](Basic.lean) and [Constructions](Constructions.lean) develop
  complementary dimension symmetry and the actual quotient by the
  annihilator of a degree-one polarization, with its induced grading and
  orientation.
* [CattaniCut](CattaniCut.lean):
  `kahlerPackage_of_convex_hyperplaneCut` proves the Kähler package on
  that hyperplane quotient, assuming only a convex polarization subset
  and the ordinary Kähler package on the original algebra.
* [MixedHodgeRiemann](MixedHodgeRiemann.lean):
  `hodgeRiemann_iff_mixedHodgeRiemann_of_convex` and
  `satisfiesMixedPackage_of_convex_hodgeRiemann` give the ordinary/mixed
  equivalence and mixed Hard Lefschetz for every convex polarization
  subset. No openness, degree-one generation, or nonempty-set
  restriction is introduced.

References: E. Cattani, [*Mixed Lefschetz theorems and Hodge–Riemann
bilinear relations*](https://doi.org/10.1093/imrn/rnn025), IMRN 2008,
Theorems 3.2, 4.2, 4.4; P. Macias Marques, C. McDaniel, A. Seceleanu,
[*Higher Lorentzian polynomials, higher Hessians, and the Hodge–Riemann
relations for graded oriented Artinian Gorenstein algebras in codimension two*](https://doi.org/10.1093/imrn/rnaf183),
IMRN 2025(13), Definitions 2.1, 2.7 and Problem 5.3.
