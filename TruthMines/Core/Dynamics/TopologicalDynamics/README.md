# Topological Dynamics: Birkhoff Recurrence, Ellis Semigroup, and Furstenberg–Weiss Multiple Recurrence

A pure-MIT Lean 4 formalization of the core foundations of topological dynamics on compact spaces,
following Auslander (*Minimal Flows and Their Extensions*), Ellis (*Lectures on Topological Dynamics*),
Furstenberg (*Recurrence in Ergodic Theory and Combinatorial Number Theory*), and Glasner (*Proximal Flows*).

## Modules and Main Theorems

| Module | Main Declarations | Summary |
|---|---|---|
| `MinimalAndRecurrence.lean` | `IsMinimalFamilySubsystem`, `IsMinimalSubsystem`, `mulAction_isMinimal_iff_isMinimalFamilySubsystem`, `exists_isMinimalFamilySubsystem`, `exists_isMinimalSubsystem`, `image_eq_of_isMinimalSubsystem`, `IsSyndetic`, `IsUniformlyRecurrent`, `isUniformlyRecurrent_iff_isMinimalSubsystem_orbitClosure`, `exists_isUniformlyRecurrent`, `birkhoff_recurrence_metric` | Minimal subsystems (reusing Mathlib's `IsInvariant` and `Set.MapsTo`), bridges to `Mathlib.Dynamics.Minimal`, Birkhoff's Minimal Subsystem Theorem, automatic surjectivity, Birkhoff–Gottschalk characterization of uniform recurrence, and Birkhoff's Recurrence Theorem. |
| `EllisSemigroup.lean` | `EllisSemigroup`, `EllisSemigroup.exists_idempotent`, `EllisSemigroup.exists_isMinimalLeftIdeal`, `EllisSemigroup.isMinimalSubsystem_eval_image`, `IsProximal`, `isProximal_iff_exists_ellis_eq`, `auslander_ellis_proximal` | Enveloping (Ellis) semigroup `E(X, T)` as a compact Hausdorff right-topological semigroup, minimal closed left ideals (via `exists_isMinimalFamilySubsystem_subset`), idempotents directly via Mathlib's `exists_idempotent_of_compact_t2_of_continuous_mul_left`, characterization of proximality, and the Auslander–Ellis Proximal Theorem. |
| `MultipleRecurrence.lean` | `NatExt`, `natExtHomeo`, `furstenberg_weiss_homeo`, `furstenberg_weiss_minimal_open`, `furstenberg_weiss_multiple_recurrence`, `exists_multiply_recurrent_point` | Compact projective natural extension converting commuting continuous self-maps into homeomorphisms, Furstenberg–Weiss Topological Multiple Recurrence (homeomorphism form, minimal open-set form, metric ε-form, and Baire-category point form yielding a single multiply recurrent point). |

## Mathlib v4.35.0 and `TruthMines/Core/` Reuse Notes

- Reuses `Mathlib.Dynamics.Flow` (`IsInvariant`), `Set.MapsTo`, `Mathlib.Dynamics.Minimal` (`MulAction.IsMinimal`, `AddAction.IsMinimal`), `Mathlib.Logic.Function.Iterate` (`Function.Commute.comp_iterate`), and `Mathlib.Topology.Algebra.Semigroup` (`exists_idempotent_of_compact_t2_of_continuous_mul_left`, `exists_idempotent_in_compact_subsemigroup`) without duplication and without introducing global orphan instances.
- Combinatorial corollaries of multiple recurrence are intentionally omitted from this package because they are already formalized upstream: Mathlib v4.35.0 proves the multidimensional Gallai–Witt / Van der Waerden theorem as `Combinatorics.exists_mono_homothetic_copy` (`Mathlib/Combinatorics/HalesJewett.lean`), and `TruthMines/Core/Combinatorics/VanDerWaerden/Palette.lean` proves the finite forcing theorem (`exists_forcing_length`).

## References

- J. Auslander, *Minimal Flows and Their Extensions*, North-Holland, 1988: Ch. 1 (Thm 1.1–1.7, minimal sets & uniform recurrence), Ch. 3 (Thm 3.1–3.14, Ellis semigroup & minimal left ideals), Ch. 5 (Thm 5.1–5.5, proximality & Auslander–Ellis).
- R. Ellis, *Lectures on Topological Dynamics*, W. A. Benjamin, 1969, Ch. 1–3 (enveloping semigroups and minimal ideals).
- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton University Press, 1981: Ch. 1 (Thm 1.15–1.17, Birkhoff recurrence), Ch. 2 (Thm 2.6, topological multiple recurrence), and Ch. 8 (Thm 8.4–8.7, enveloping semigroup & Auslander–Ellis proximal theorem).
- H. Furstenberg and B. Weiss, *Topological dynamics and combinatorial number theory*, J. Analyse Math. 34 (1978), 61–85 (Thm 1.4 & Thm 1.5).
- E. Glasner, *Proximal Flows*, Lecture Notes in Mathematics 517, Springer, 1976, Ch. I–II.

## License

MIT (`SPDX-License-Identifier: MIT`).
