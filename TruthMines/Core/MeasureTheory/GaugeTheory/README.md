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
equal to that specialization. This consolidation neither changes the
Wilson theory nor claims a new mass-gap or continuum result.
