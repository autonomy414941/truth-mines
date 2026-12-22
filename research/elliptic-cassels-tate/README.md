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

The intended theorem is the standard absolute local invariant for finite extensions of the p-adics, with its arithmetic Frobenius normalization and restriction degree formula. The outstanding connections are the real unramified transitions for the bar computation, gluing the chosen charts to an invariant independent of representatives and choices, and the absolute degree formula. No assertion about global reciprocity, global degree-three vanishing, or the Cassels–Tate pairing is made here. The classical reference is J. S. Milne, Class Field Theory, chapter III, Proposition 1.8 and Theorem 2.1.
