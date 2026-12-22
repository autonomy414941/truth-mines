# Cassels–Tate foundation: local invariant work in progress

This is a preservation and pre-submission review snapshot, not a completed theorem or a proposed contribution. It uses genuine continuous Galois cohomology, actual field-unit actions and finite local towers. Sources are outside the main formalization module globs.

Kernel-checked milestone entry points are the finite-stage inflation maps, their exhaustiveness for absolute continuous degree-two cohomology, the bound for finite relative degree-two cohomology, the actual local ramification degree identity, the valuation description of the finite unramified invariant, and the true Frobenius restriction rule. The relevant top-level source files are listed below with their scope:

- `CasselsAbsoluteFiniteH2InflationScratch.lean`: injection and exhaustiveness by actual finite Galois stages.
- `CasselsPadicRelativeH2SizeScratch.lean`: finite relative degree bound in arbitrary finite Galois towers.
- `CasselsLocalRamifiedUnramifiedBaseChangeScratch.lean`: matching relative degree and actual uniformizer exponent.
- `CasselsUnramifiedRelativeInvariantScratch.lean`: valuation modulo degree in finite unramified relative cohomology.
- `CasselsUnramifiedFrobeniusRestrictionScratch.lean`: actual restriction of Galois automorphisms and the residue-degree power rule.
- `CasselsTransportedSubgroupEvenScratch.lean`: comparison of native restriction with the index-power generator.

Further kernel-checked milestones:

- `CasselsPAdicInflatedUniformizerScratch.lean`: the actual finite Galois compositum, restriction of inflation and vanishing of every inflated class from the degree-matched unramified stage over the upper field.
- `CasselsH2ActualGaloisTowerScratch.lean`: the native finite Galois-tower inflation–restriction exact sequence, with Hilbert 90, and the square used in the compositum.
- `CasselsAbsoluteStageInflationNaturalityScratch.lean`: inflation from finite stages commutes with passage to the genuine absolute continuous classes.
- `CasselsUnramifiedRationalInvariantScratch.lean`: the finite valuation evaluation, including the uniformizer generator and the positive normalization in rational numbers modulo integers.

- `CasselsPAdicRelativeInflationImagesScratch.lean`: equality of the two actual inflated images in the common field-unit cohomology (the finite comparison in Milne III, Proposition 1.8).
- `CasselsBarH2CarryClassScratch.lean`: explicit positive carry normalization in the bar complex and the finite coordinate bijection, under the already established cyclic cardinality formula and uniformizer evaluation. The group coordinate is oriented by the chosen generator.

The absolute-stage comparison now also passes a kernel check:

- `CasselsPAdicAbsoluteUnramifiedCoverScratch.lean`: every genuine absolute continuous H² class of field units has a representative inflated from an actual finite unramified stage, with the two algebraic-closure models compared through finite stages.
- `CasselsAbsoluteUnitRestrictionScratch.lean`: actual continuous restriction using the native absolute Galois group homomorphism and the real inclusion of algebraic-closure units.
- `CasselsBarH2InflationScratch.lean`: inflation preserves the bar invariant under the specified generator and valuation compatibilities; `CasselsPAdicLiftBarOrderScratch.lean` checks the actual local coefficient valuation and uniformizer value.

The arithmetic normalization and actual unramified transition now pass targeted kernel checks:

- `CasselsPAdicBarInvariantValueScratch.lean`: an actual base uniformizer carry has invariant (1/n) in degree (n), with arithmetic Frobenius; the stage invariant is injective.
- `CasselsPAdicBarTransitionScratch.lean`: actual included unramified stages have exactly equal oriented invariants after their native H² inflation. The residue generator and order are compared in the actual common algebraic closure.
- `CasselsBarH2RestrictionScratch.lean`: at the finite bar-complex level, restriction along a subgroup of index (f) with coefficient valuation scaling (e) multiplies the rational class by (ef). The integer correction to the raw sum need not vanish as an integer.

The intended downstream use is the Cassels–Tate residual construction on the existing elliptic-curve cohomology. The following additional entry points are kernel-checked:

- `CasselsPAdicAbsoluteInvariantGlueScratch.lean` and `CasselsPAdicAbsoluteBrauerExistenceScratch.lean`: the actual absolute continuous field-unit H² of a finite p-adic intermediate field is isomorphic to rational numbers modulo integers, by gluing the arithmetic-positive charts into the genuine absolute cohomology type.
- `CasselsPAdicInvariantChoicesScratch.lean`: the finite stage formula is independent of the uniformizer and absolute Frobenius lift.
- `CasselsNativeTwoCochainNaturalityScratch.lean`: the ordinary continuous H² map acts on the actual inhomogeneous representatives by pullback and the equivariant coefficient map. `CasselsInnerActionH2Scratch.lean` gives the locally constant primitive for simultaneous inner conjugation and coefficient action.

Closure-model independence, the actual absolute restriction degree formula, and the full Cassels–Tate construction remain separate. In particular, the finite bar formula is not yet an absolute restriction theorem. There is no claim here of global degree-three vanishing, choice independence of Cassels–Tate, or a new local invariant theorem. See [Milne, Class Field Theory, ch. III](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=109). Prior Lean source already states the [local invariant](https://n-yamaguchi-0729.github.io/NYLL/modules/Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalInvariant/) and the [global exact sequence](https://github.com/n-yamaguchi-0729/NYLL/blob/62bbd45d58434d117905b0afd54fd487db8dd101/Nyll/ClassFieldTheory/GlobalClassFieldTheory/Brauer/HasseNoether.lean#L172); this branch does not incorporate that library or claim novelty for those theorems.
