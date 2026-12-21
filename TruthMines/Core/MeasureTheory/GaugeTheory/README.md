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
