# Structural Reductions, Sharp Gap Bounds, and Barriers for the Lonely Runner Open Regime

Pure-kernel Lean 4 formalization of Diophantine and arithmetic structural reductions,
unconditional and lacunary gap lower bounds, Cusick's view-obstruction equivalence, and
obstruction theorems for the **Lonely Runner Conjecture** in the `n ≥ 8` (`k ≥ 7` moving
runners) and general open regime.

This package is complementary to `TruthMines.LonelyRunnerSpectralGap`: whereas
`LonelyRunnerSpectralGap` studies Fourier/Fejér Riesz-product minorants and odd signed
relations, `LonelyRunnerOpenRegime` formalizes the elementary Diophantine, modular-sieve,
nested-interval, and lattice-geometric foundations.

## Modules

* **`Defs.lean`**: Defines `fracDist`, `IsLonelyAt`, `HasLonelyGap`,
  `LonelyRunnerConjectureAt`, and `AlmostLonelyAt`; proves basic circle-distance
  properties (`0 ≤ fracDist x ≤ 1/2`, integer-shift invariance, negation symmetry, and exact
  equivalence with lattice distance `∀ m : ℤ, δ ≤ |x - m|`); and proves via Dirichlet's
  pigeonhole principle that `{1, 2, ..., k}` admits no lonely gap `> 1 / (k + 1)`
  (`dirichlet_sharpness_witness`, `canonical_speeds_gap_le`).
* **`Reductions.lean`**: Formalizes sign, dilation, and permutation invariances; Wills'
  rational-to-positive-integer reduction (`rational_to_positive_integer_reduction`);
  primitive `gcd = 1` reduction (`primitive_gcd_reduction`); the modular circle spacing
  lemma (`exists_nat_lt_fracDist_add_mul_div_ge`); and the codimension-1 coprime-modulus
  extension theorem (`gcd_extension_lonely`, `minimal_counterexample_no_codim1_gcd`).
* **`GapBounds.lean`**: Proves the unconditional universal lower bound `HasLonelyGap v δ`
  for all `δ < 1 / (2 * k)` (`universal_gap_lower_bound`), attainment of `1 / (2 * k)` on
  `[0, 1]` for positive integer speeds (`integer_universal_gap_attained`), the general
  geometric-ratio nested-interval bound `δ = (r - 2) / (2 * (r - 1))` for `r > 2`
  (`lacunary_gap_lower_bound`), and Bohman–Holzman–Kleitman's lacunary loneliness criterion
  `r ≥ 2 * k / (k - 1) ⟹ HasLonelyGap v (1 / (k + 1))` (`lacunary_loneliness_threshold`).
* **`Barriers.lean`**: Establishes Cusick's shifted-lattice view-obstruction equivalence
  (`view_obstruction_iff_hasLonelyGap`), the first-moment union-bound collapse at
  `δ ≥ 1 / (2 * k)` (`first_moment_threshold_collapse`), and the bounded-modulus
  finite-prime sieve obstruction (`bounded_modulus_sieve_obstruction`).
* **`Questions.lean`**: Registers the three settled summary theorems
  (`DirichletSharpnessAndPrimitiveReduction`, `UniversalAndLacunaryGapBounds`,
  `ViewObstructionAndOpenRegimeBarriers`) and the open frontier conjectures
  (`LonelyRunnerConjectureFrom13MovingRunners`, `LonelyRunnerConjectureGeneral`) via
  `@[open_question]`.

## Verification

All proofs are pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).
