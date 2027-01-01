# Poincaré's Theory of Orientation-Preserving Circle Homeomorphisms and Rotation Numbers

This directory formalizes **Poincaré's theory of orientation-preserving circle homeomorphisms
and rotation numbers** on the unit additive circle `AddCircle (1 : ℝ)` (`ℝ / ℤ`) — covering
universal covering lifting and degree classification, the intrinsic circle rotation number and
its `C⁰` continuity, Poincaré's periodic orbit structure, uniform minimal period, and asymptotic
periodicity for rational rotation numbers, and Poincaré's continuous monotone semiconjugacy,
unique minimal set, Cantor/circle dichotomy, and topological conjugacy theorem for irrational
rotation numbers (Katok–Hasselblatt 1995, Chapter 11, §§11.1–11.2; de Melo–van Strien 1993,
Chapter I, §1; Brin–Stuck 2002, Chapter 7, §7.1).

## Gap in Mathlib v4.35.0 and `TruthMines/Core/`

Mathlib v4.35.0 provides `CircleDeg1Lift` / `CircleDeg1Liftˣ`, the lift-level translation number
`CircleDeg1Lift.translationNumber`, `CircleDeg1Lift.translationNumber_eq_rat_iff`, and a
possibly discontinuous monotone semiconjugacy `CircleDeg1Lift.units_semiconj_of_translationNumber_eq`
(`Mathlib/Dynamics/Circle/RotationNumber/TranslationNumber.lean`), together with `AddCircle (1 : ℝ)`,
`AddCircle.isCoveringMap_coe`, `AddCircle.addOrderOf_coe_rat`, `Monotone.continuous_of_denseRange`, `dense_addSubgroupClosure_pair_iff`, `Function.IsPeriodicPt`,
`Function.minimalPeriod`, `omegaLimit`, `Perfect`, `IsNowhereDense`, and `IsTotallyDisconnected`.
All of these are reused directly here without duplication.

As explicitly noted in the module docstring and TODO list of Mathlib's `TranslationNumber.lean`,
Mathlib v4.35.0 does **not** formalize:

1. Lifting circle homeomorphisms `AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)` to `ℝ ≃ₜ ℝ`, the
   degree `±1` classification (`IsOrientationPreserving` / `IsOrientationReversing`), or the
   exact correspondence `0 → ℤ → CircleDeg1Liftˣ → Homeo⁺(S¹) → 1`.
2. The intrinsic circle rotation number `rotationNumber` on `AddCircle (1 : ℝ)`, its negation
   under orientation-reversing conjugacy, the sharp universal displacement bound
   `|(F ^ n) x - x - n * τ(F)| < 1` for all `x, n`, or **`C⁰` continuity** of translation and
   rotation numbers (Katok–Hasselblatt, Proposition 11.1.6).
3. The **Uniform Minimal Period Theorem** (every periodic point has minimal period
   `addOrderOf (rotationNumber f hf)`, Katok–Hasselblatt Proposition 11.1.4) and **Asymptotic
   Periodicity** for rational rotation numbers (every forward circle orbit and forward/backward lifted orbit converges to a
   periodic orbit, Katok–Hasselblatt Proposition 11.2.2).
4. **Poincaré's Classification Theorem for irrational rotation number** (Katok–Hasselblatt
   Theorem 11.2.7 and Corollary 11.2.8): orbit order preservation, automatic continuity,
   surjectivity, and uniqueness (up to additive constant) of the monotone semiconjugacy `H` and
   its circle descent `h : C(AddCircle 1, AddCircle 1)`, universality of the `ω`-limit set /
   unique minimal closed invariant set `minimalSet f`, perfectness and the circle-vs.-Cantor
   dichotomy, and topological conjugacy to rigid irrational rotation when a dense orbit exists.

## Modules

| Module | Contents |
|---|---|
| `Lift.lean` | Regularity (`continuous_of_units`, `strictMono_of_units`, `uniformContinuous_of_continuous`), bounded oscillation (`abs_sub_sub_lt_one`), descent `toCircleMap` / `toCircleHomeomorph`, universal covering lifting (`existsUnique_continuous_lift`, `exists_homeomorph_lift`), degree `±1` classification (`degree_eq_one_or_neg_one_of_homeomorph_lift`), `IsOrientationPreserving`, `IsOrientationReversing`, and uniqueness up to `ℤ` (`toCircleHomeomorph_eq_iff`). |
| `RotationNumber.lean` | Intrinsic circle rotation number `circleRotationNumber` / `rotationNumber`, invariance under orientation-preserving conjugacy and negation under orientation-reversing conjugacy (`translationNumber_conjByDegNegOne`, `rotationNumber_conj_of_reversing`), sharp displacement bounds (`abs_pow_sub_sub_mul_translationNumber_le_one`, `abs_pow_sub_sub_mul_translationNumber_lt_one`), and `C⁰` continuity (`exists_delta_abs_translationNumber_sub_lt`, `tendsto_translationNumber_of_tendstoUniformly`, `tendsto_rotationNumber_of_tendstoUniformly`). |
| `PeriodicOrbits.lean` | Periodic-point equivalence on `AddCircle (1 : ℝ)` (`exists_mem_periodicPts_iff_isOfFinAddOrder_rotationNumber`), Uniform Minimal Period Theorem (`minimalPeriod_eq_of_translationNumber_eq_div`, `minimalPeriod_eq_addOrderOf_rotationNumber`, `minimalPeriod_eq_of_mem_periodicPts`), and Asymptotic Periodicity (`tendsto_pow_mul_sub_of_translationNumber_eq_div`, `tendsto_zpow_neg_mul_add_of_translationNumber_eq_div`, `exists_minimalPeriod_tendsto_iterate_mul`, `omegaLimit_eq_periodicOrbit_of_isOfFinAddOrder`). |
| `Semiconjugacy.lean` | Poincaré orbit order preservation (`zpow_add_lt_zpow_add_iff`), forward-orbit density of irrational rotations (`dense_tail_nat_nsmul_add_of_irrational`), automatic continuity, surjectivity, and uniqueness up to constant (`continuous_of_semiconj_irrational`, `semiconj_unique_up_to_const`), Poincaré's Semiconjugacy Theorem (`exists_continuous_semiconj_translation`, `exists_continuous_surjective_semiconj_rotation`), universal `ω`-limit / unique minimal set, perfectness, and Cantor/circle dichotomy (`omegaLimit_eq_nonFlatSet`, `minimalSet_subset_of_isClosed_invariant`, `minimalSet_perfect`, `minimalSet_eq_univ_or_cantor`), and Poincaré's Topological Conjugacy Theorem (`tfae_minimal_conj_irrational_rotation`, `exists_orientationPreserving_conj_rotation_of_dense_orbit`). |

## Key Declarations

| Declaration | Module | Summary |
|---|---|---|
| `toCircleHomeomorph`, `toCircleHomeomorph_eq_iff` | `Lift` | Canonical descent `CircleDeg1Liftˣ → AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)` with kernel `ℤ`. |
| `exists_homeomorph_lift`, `degree_eq_one_or_neg_one_of_homeomorph_lift` | `Lift` | Every circle homeomorphism lifts to `ℝ ≃ₜ ℝ` of degree `+1` or `-1`. |
| `IsOrientationPreserving`, `IsOrientationReversing`, `isOrientationPreserving_or_reversing` | `Lift` | Partition of circle homeomorphisms into orientation-preserving and orientation-reversing maps. |
| `rotationNumber`, `rotationNumber_conj_of_preserving`, `rotationNumber_conj_of_reversing` | `RotationNumber` | Well-defined rotation number in `AddCircle (1 : ℝ)`, preserved by orientation-preserving conjugacy and negated by orientation-reversing conjugacy. |
| `abs_pow_sub_sub_mul_translationNumber_lt_one` | `RotationNumber` | Sharp universal bound `|(F^n) x - x - n * τ(F)| < 1` for all `x : ℝ` and `n : ℕ`. |
| `exists_delta_abs_translationNumber_sub_lt`, `tendsto_rotationNumber_of_tendstoUniformly` | `RotationNumber` | `C⁰` continuity of translation and rotation numbers (Katok–Hasselblatt, Prop. 11.1.6). |
| `minimalPeriod_eq_addOrderOf_rotationNumber` | `PeriodicOrbits` | Uniform Minimal Period Theorem (Katok–Hasselblatt, Prop. 11.1.4). |
| `exists_minimalPeriod_tendsto_iterate_mul`, `omegaLimit_eq_periodicOrbit_of_isOfFinAddOrder` | `PeriodicOrbits` | Asymptotic periodicity for rational rotation numbers (Katok–Hasselblatt, Prop. 11.2.2). |
| `zpow_add_lt_zpow_add_iff` | `Semiconjugacy` | Poincaré orbit order preservation for irrational translation number. |
| `exists_continuous_semiconj_translation`, `exists_continuous_surjective_semiconj_rotation`, `semiconj_unique_up_to_const` | `Semiconjugacy` | Poincaré's Semiconjugacy Theorem with continuity, surjectivity, and uniqueness up to constant (Katok–Hasselblatt, Thm. 11.2.7). |
| `minimalSet_subset_of_isClosed_invariant`, `minimalSet_perfect`, `minimalSet_eq_univ_or_cantor` | `Semiconjugacy` | Unique minimal closed invariant set (= universal `ω`-limit set), perfectness, and circle-vs.-Cantor dichotomy (Katok–Hasselblatt, Thm. 11.2.7). |
| `tfae_minimal_conj_irrational_rotation`, `exists_orientationPreserving_conj_rotation_of_dense_orbit` | `Semiconjugacy` | Five-way classification and Poincaré's Topological Conjugacy Theorem (Katok–Hasselblatt, Cor. 11.2.8). |

## References

- H. Poincaré, *Sur les courbes définies par les équations différentielles (III)*, J. Math. Pures
  Appl. (4) 1 (1885), 167–244.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications 54, Cambridge University Press (1995),
  Chapter 11, §§11.1–11.2 (Propositions 11.1.1, 11.1.4, 11.1.6, 11.2.2; Theorem 11.2.7;
  Corollary 11.2.8).
- W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 25, Springer (1993), Chapter I, §1.
- M. Brin and G. Stuck, *Introduction to Dynamical Systems*, Cambridge University Press (2002),
  Chapter 7, §7.1.
