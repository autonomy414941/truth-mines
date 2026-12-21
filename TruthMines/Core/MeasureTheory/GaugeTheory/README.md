# Shared lattice gauge foundations

[`SUNHaar.lean`](SUNHaar.lean) is the existing compact `SU(N)` group and
normalized bi-invariant probability Haar construction from the 4D
plaquette-correlation formalization. It uses Mathlib's
`Matrix.specialUnitaryGroup`, `entry_norm_bound_of_unitary`, and
`Measure.haarMeasure` normalized on the whole group. The standard Mathlib
Borel instances supply measurability of multiplication and inversion.
Mathlib's left-invariance instances for right-translation and inversion
pushforwards, together with uniqueness at total mass one, give the remaining
invariances without repeating their pushforward proofs.

Both the periodic 4D plaquette-correlation and the `SU(3)` Griffiths
packages use this same implementation. The latter takes
`sunHaar 3`; the previous specialized construction was definitionally
equal to that specialization.

[`Lattice4DWilson.lean`](Lattice4DWilson.lean) contains the existing finite
periodic geometry, Wilson action, and real and complex expectations.
[`FiniteVolumeWilsonMeasure.lean`](FiniteVolumeWilsonMeasure.lean) contains
the existing normalized density, probability measure, and real and complex
integral comparisons, using the same Bochner argument. The SU(3) Griffiths model uses the constant-side-length
specialization. The periodic infinite-volume lift stays with the original
plaquette package. Neither consolidation claims a new mass-gap or
continuum result.

[`TimeReflectionAction.lean`](TimeReflectionAction.lean) gives the existing
site-plane time reflection, Wilson action invariance, and even-time half-torus
split. Both reflection proofs use its single pair of dependent-product
coordinate evaluations for the Mathlib measurable splitting equivalence.
[`TimeShift.lean`](TimeShift.lean) contains the finite periodic Euclidean
time translations and their measure and action invariance. The existing
site-reflection positivity and semidefinite pairing are in
[`OSReflectionPositivity.lean`](OSReflectionPositivity.lean), and are used by
the plaquette package's physical Hilbert space and periodic Wilson limit.
The site statement applies to closed positive-half observables; its Wilson
coupling need not be nonnegative. The correlator-specific zero-slice and
infinite-volume arguments remain in their original package.

[`LinkReflectionGeometry.lean`](LinkReflectionGeometry.lean) gives the
existing finite link-plane reflection, crossing links, positive-half
support, paired configurations, and product-Haar change of variables.
[`LinkReflectionAction.lean`](LinkReflectionAction.lean) gives the exact
crossing plaquette action split and its matrix-entry expansion. The
existing finite link-reflection proof uses both shared modules, and the
infinite-volume Wilson observables directly use the shared geometry.
The finite link positivity proof remains in the plaquette package at
this stage.
