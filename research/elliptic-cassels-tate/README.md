# Cassels–Tate foundation: local invariant work in progress

This is a preservation and pre-submission review snapshot, not a completed theorem or a proposed contribution. It uses genuine continuous Galois cohomology, actual field-unit actions and finite local towers. Sources are outside the main formalization module globs.

Kernel-checked milestone entry points are the finite-stage inflation maps, their exhaustiveness for absolute continuous degree-two cohomology, the bound for finite relative degree-two cohomology, the actual local ramification degree identity, the valuation description of the finite unramified invariant, and the true Frobenius restriction rule. The relevant top-level source files are listed below with their scope:

- `CasselsAbsoluteFiniteH2InflationScratch.lean`: injection and exhaustiveness by actual finite Galois stages.
- `CasselsPadicRelativeH2SizeScratch.lean`: finite relative degree bound in arbitrary finite Galois towers.
- `CasselsLocalRamifiedUnramifiedBaseChangeScratch.lean`: matching relative degree and actual uniformizer exponent.
- `CasselsUnramifiedRelativeInvariantScratch.lean`: valuation modulo degree in finite unramified relative cohomology.
- `CasselsUnramifiedFrobeniusRestrictionScratch.lean`: actual restriction of Galois automorphisms and the residue-degree power rule.
- `CasselsTransportedSubgroupEvenScratch.lean`: comparison of native restriction with the index-power generator.

The intended theorem is the standard absolute local invariant for finite extensions of the p-adics, with its arithmetic Frobenius normalization and restriction degree formula. The outstanding connections are to compose the verified local ingredients on a common finite Galois stage, then prove compatibility and independence of representatives. No assertion about global reciprocity, global degree-three vanishing, or the Cassels–Tate pairing is made here. The classical reference is J. S. Milne, Class Field Theory, chapter III, §1.
