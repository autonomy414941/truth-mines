# Evaluation duality for group and Tate cohomology

**Classical source:** Kenneth S. Brown, *Cohomology of Groups*, Graduate
Texts in Mathematics 87, Springer (1982), Chapter VI, §7, Proposition 7.1,
pp. 145–146 ([publisher edition](https://doi.org/10.1007/978-1-4684-9327-6)).
The opposite degree for Tate cohomology is the same shift appearing in
the subsequent duality discussion in VI §7. The proof here uses the
native norm-connected Tate complex directly.

For a discrete group G and an arbitrary integral G-representation A, use
the character module Hom(A,Q/Z) with the contragredient action: evaluation
of g acting on a character at a is evaluation of the character at
g⁻¹ acting on a. Ordinary group cohomology with character coefficients
in degree n is linearly equivalent to the Q/Z character module of
ordinary group homology of A in degree n.

For a finite group, the corresponding Tate theorem holds in **all
integer degrees**: Tate cohomology with character coefficients in
degree -n-1 identifies with the Q/Z character module of Tate cohomology
of A in degree n. There is no finiteness, freeness, or torsion
assumption on the integral coefficient representation. The pairing
is nondegenerate in both arguments; the displayed character-duality
isomorphism is in the stated direction, without asserting arbitrary
infinite abelian groups are reflexive.

## Primary declarations

* [GroupEvaluationDuality](GroupEvaluationDuality.lean):
  `rationalCircleCharacterRep` uses Mathlib's internal Hom into the
  trivial `AddCircle (1 : ℚ)` representation. The functor
  `rationalCircleDualFunctor` is the native linear Yoneda functor with
  that coefficient object. Its homology-preservation proof uses the
  divisibility and injectivity of Q/Z, not a finiteness assumption.
  `ordinaryBarEvaluation` is evaluation on the actual inhomogeneous
  bar chains, given by the universal property of the finitely supported
  tuple. `ordinaryBarEvaluation_adjoint` gives the exact adjunction of
  the native differentials. `ordinaryGroupEvaluationDuality` and
  `ordinaryGroupEvaluationDuality_classes` give the isomorphism and the
  evaluation of represented classes on actual cycles.
* [TateEvaluationDuality](TateEvaluationDuality.lean):
  `finiteBarEvaluation` uses the finite-index direct-product/direct-sum
  equivalence. `finiteBarEvaluation_adjoint` and
  `tateNormEvaluation_adjoint` prove adjointness across both halves of
  the actual Tate complex, including the norm connecting degrees
  -1 and 0. The norm proof uses the inversion permutation of the group.
  `tateEvaluationReflect_eq` identifies the order reversal with -n-1.
  `tateGroupEvaluationDuality` is the all-integer-degree equivalence.
  `tateGroupEvaluationDuality_classes` gives its evaluation formula
  on the reflected-degree representative. The
  `tateGroupEvaluationDuality_reflected_apply` comparison identifies
  the exact same evaluation map in both degree notations. The four
  ordinary/Tate nondegeneracy theorems use the existing separation
  property of Mathlib's character module.
* [EvaluationDualityNaturality](EvaluationDualityNaturality.lean):
  `rationalCircleCharacterMap` uses the standard contravariant
  internal-Hom precomposition. The two main
  `ordinaryGroupEvaluationDuality_naturality` and
  `tateGroupEvaluationDuality_naturality` declarations prove
  compatibility with every coefficient morphism, with the actual
  Mathlib (co)homology functor maps, including the usual Tate index -n-1.

The categorical `rationalCircleDualHomologyIso_evaluation` and
`shortComplexCharacterEvaluation` establish the cycle-evaluation
identity for the canonical character-dual homology iso, ensuring that
the final class formulas are not merely the existence of unrelated
abstract abelian group isomorphisms.

## Scope and existing foundations

All group, representation, coefficient, homology, cohomology and Tate
complexes are the original Mathlib types. The two native bar
differentials and the actual norm occur in the proofs. Mathlib already
provides the character functor, injectivity of divisible modules,
generic homology comparisons, ordinary bar complexes and the
norm-connected Tate complex. It does not provide the evaluation
comparison of these bar terms and norm, the all-integer duality on
its Tate complex, or its evaluation formulas and coefficient
naturality. These comparison results were not found in Core either;
no new external mathematics or priority claim is made.

This is the evaluation duality theorem, not the additional
identification with a negative-degree cup/cap product and fundamental
class in Brown VI §7.2–7.3. Nor is it Tate local-field or Poitou–Tate
duality.
