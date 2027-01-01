# Absolute Galois group and étale cohomological dimension of a finite field

The classical absolute Galois group of a finite field is canonically the
profinite integers, with 1 corresponding to arithmetic Frobenius. A
discrete torsion Galois module has continuous H0 and H1 given by the
kernel and cokernel of Frobenius minus identity, and all higher continuous
cohomology groups vanish. This applies to the actual small étale cohomology
of the finite field using its geometric Galois stalk. The H1 of the
trivial two-element module is nonzero.

## Standard source and declarations

J. S. Milne, [Lectures on Étale Cohomology](https://www.jmilne.org/math/CourseNotes/LECc.pdf),
§14, the finite-field absolute Galois group and continuous cohomology
calculation following Proposition 14.15; §15, cohomological dimension
of a finite field. For the underlying field-to-Galois cohomology
comparison, see [Stacks Project, Lemma 59.59.2(3)](https://stacks.math.columbia.edu/tag/03QU),
already realized in Core.

* `Arith/FiniteFieldAbsoluteGalois.lean`:
  `finiteFieldAbsoluteGaloisEquiv` is an isomorphism of actual
  topological groups from the existing `Multiplicative ZHat` to the
  Krull group of any algebraic closure of a finite field;
  `finiteFieldAbsoluteGaloisEquiv_natCast` identifies the image of every
  natural exponent with the corresponding power of the true arithmetic
  Frobenius.
* `EllipticArithmetic/Cohomology/ContinuousGroupEquivalence.lean`:
  `continuousGroupRestrictIso` and `continuousGroupRestrictEquiv` are
  the actual native continuous cohomology restriction under a
  topological group isomorphism, in every degree.
* `EllipticArithmetic/Cohomology/FiniteFieldCohomology.lean`:
  `finiteFieldContinuousH0Equiv`, `finiteFieldContinuousH1Equiv`,
  `finiteFieldContinuousH1Equiv_cocycle` (the canonical evaluation of
  a representing crossed homomorphism at arithmetic Frobenius),
  `finiteFieldContinuousH_succ_succ_subsingleton`, and
  `finiteFieldContinuousH1_trivialZModTwo_nontrivial`.
* `FiniteFieldEtaleCohomology.lean`: `finiteFieldEtaleH0Equiv`,
  `finiteFieldEtaleH1Equiv`,
  `finiteFieldEtaleH_succ_succ_subsingleton`, and
  `finiteFieldEtaleH1_torsion_nontrivial` (an actual torsion abelian
  sheaf with nonzero H1), on the small étale site of the field.

## Construction and integration

Mathlib already supplies the finite-stage Frobenius automorphism, its exact
order, finite Galois extension theory, extensions of each positive degree,
and the topological inverse limit description of an infinite Galois group.
For each finite Galois intermediate field, reduce a profinite integer
modulo the degree and raise the finite-stage Frobenius to that exponent.
These maps respect addition and are continuous. By density of the natural
integers and restriction of arithmetic Frobenius, the maps are compatible
in the actual finite Galois diagram. Directed compactness and the
surjectivity of every finite-stage map give surjectivity into its inverse
limit. Every positive extension degree occurs inside the algebraic
closure, so injectivity follows from injectivity of the finite Frobenius
power parametrization and separation by the existing profinite integer
reductions. Compactness and Hausdorffness give inverse continuity. This
uses the actual `InfiniteGalois.continuousMulEquivToLimit` rather than
postulating a procyclic absolute group.

The native continuous cohomology restriction along a topological group
equivalence is invertible by applying the native composition law to the
inverse equivalence and identity coefficient maps. The existing
`ProcyclicCohomology` package computes the torsion continuous cohomology
of `Multiplicative ZHat` in all degrees. Its canonical H1 evaluation is
transported using the existing `discreteH1Comparison_map` cocycle
naturality; this gives the evaluation at arithmetic Frobenius itself.

The established `fieldEtaleContinuousCohomologyEquiv` for every field,
separable closure, abelian sheaf and degree now supplies the stated
comparisons in the special case of finite fields. The coefficient type
on the étale side is the native discrete Galois module arising from the
geometric stalk; torsion is required elementwise there. Finite fields
are perfect, so the separable closure is an algebraic closure.
No finite-exponent or finite-coefficient restriction is imposed.
The trivial two-element module is transported back to an actual étale
sheaf through the inverse of the native sheaf equivalence; its geometric
stalk is identified by the counit, proving torsion and nonzero H1.
These results use the universe-zero coefficient and group types of
the existing profinite-integer computation. The group isomorphism itself
allows arbitrary field universes.

The scope is discrete torsion coefficients (H0 requires no torsion),
not arbitrary nondiscrete or nontorsion higher cohomology. There is
no assertion concerning higher-dimensional schemes or base change.
