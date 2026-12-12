import TruthMines.Frontier
import TruthMines.CollatzBurstMixingAndParadoxicalCollapse.ParadoxicalCollapseAndEquivalences

/-!
# Named Questions and Frontier for Collatz Burst Mixing and Paradoxical Collapse

This module registers the open frontier propositions for the Collatz conjecture and paradoxical
accelerated trajectories alongside the pure-kernel refutation of Edward Y. Chang's March 2026
One-Bit Orbit-Mixing Open Problem (`arXiv:2603.25753v1`, §5.9 Eq. 16), its exact Syracuse
valuation-reserve repair, the all-depth Map Balance Theorem with parity alternation, Olivier Rozier
and Claude Terracol's dyadic paradoxical cascade and equivalent bounded-horizon collapse
(`arXiv:2502.00948v5`, *Discrete Mathematics* 2026), the five-way structural equivalence for the
Collatz conjecture, and the global all-horizon small-parameter paradoxical thresholds.

## Open frontier questions
* `CollatzGlobalConvergenceQuestion`: every positive integer `n ≥ 1` reaches `1` under iterated
  application of `standardCollatz`.
* `RozierTerracolParadoxicalFinitenessQuestion`: Rozier and Terracol's finiteness conjecture that
  only finitely many pairs `(start, steps)` satisfy `IsParadoxicalAccelTrajectory start steps`
  (proved below to be equivalent to `CollatzBoundedParadoxicalHorizonQuestion`).

## Settled questions (refuted and proved)
* `ChangDominantModThirtyTwoBurstEndBalanceQuestion` (**refuted** by
  `changDominantModThirtyTwoBurstEndBalanceQuestion_refuted`): Chang's Open Problem 5.9 Eq. (16)
  claiming uniform bit-`4` balance within margin `δ < 1/2` of `1/2` along dominant `1 (mod 8)`
  burst-ending times of convergent odd starting integers `n > 2^68`.
* `ChangAllDepthMapBalanceAndParityAlternationSettlement`: dominant `1 (mod 8)` mod-`32` gap
  dichotomy, `2^depth` lift invariance, and the all-depth Map Balance Theorem (`depth ≥ 5`) with
  exact `±1` parity alternation.
* `ChangDualPolarityConvergentExtremesAndApertureSettlement`: dual-polarity infinite families of
  convergent odd starting integers above any threshold realizing both extreme bit-`4` ratios `0`
  and `1` across arbitrarily many dominant burst-ending steps (via two-sided `3`-adic period
  bracketing), together with the floor-sustained Syracuse Diophantine upper aperture and
  mean-halving collapse (`2 * steps ≤ V_steps(n) → n = 1`).
* `RozierTerracolDyadicCascadeAndBoundedHorizonCollapseSettlement`: pure-arithmetic one-sided
  multiplicative accumulation of `3^q / 2^E` at `1` from below, Rozier–Terracol Theorem 3.2,
  exact equivalence between bounded paradoxical horizon and Rozier–Terracol finiteness
  (`start ≤ 3 ^ steps`), and Rozier–Terracol Corollary 3.3.
* `CollatzFiveWayStructuralEquivalenceAndParadoxicalThresholdsSettlement`: five-way exact
  equivalence for `CollatzConjectureStatement`, sharp minimum paradoxical length `steps = 8`,
  complete length-`8` census `{7, 9, 18, 19, 25}`, and global all-horizon exclusion of paradoxical
  trajectories with `≤ 4` odd steps.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CollatzBurstMixingAndParadoxicalCollapse

/-! ## Open frontier questions -/

/-- **The Collatz Conjecture (`3n + 1` Problem):**
Does every positive integer `n ≥ 1` reach `1` after finitely many iterations of `standardCollatz`? -/
@[open_question, search_keys "Collatz conjecture" "Syracuse problem" "Lothar Collatz" "accelerated Collatz map" "three n plus one"]
def CollatzGlobalConvergenceQuestion : Prop :=
  CollatzConjectureStatement

/-- **Rozier–Terracol Paradoxical Trajectory Finiteness Conjecture (`arXiv:2502.00948v5`):**
Are there only finitely many pairs `(start, steps)` with `start > 2` and `steps ≥ 1` such that
`3 ^ accelOddCount start steps < 2 ^ steps` and `start ≤ (accelCollatz^[steps]) start`? -/
@[open_question, search_keys "Paradoxical behavior in Collatz sequences" "Rozier Terracol" "paradoxical Collatz sequences" "arXiv:2502.00948"]
def RozierTerracolParadoxicalFinitenessQuestion : Prop :=
  {p : ℕ × ℕ | IsParadoxicalAccelTrajectory p.1 p.2}.Finite

/-- Equivalent bounded-horizon formulation of `RozierTerracolParadoxicalFinitenessQuestion`
(proved equivalent via `paradoxical_start_le_pow_three` in
`bounded_paradoxical_horizon_iff_finite_paradoxicalTrajectories`): uniform upper bound `maxSteps`
on the length `steps` of every paradoxical accelerated Collatz trajectory `(start, steps)`. -/
def CollatzBoundedParadoxicalHorizonQuestion : Prop :=
  ∃ maxSteps : ℕ, ∀ start steps : ℕ,
    IsParadoxicalAccelTrajectory start steps → steps ≤ maxSteps

/-! ## Settled questions -/

/-- **Chang's One-Bit Orbit-Mixing Open Problem (`arXiv:2603.25753v1`, §5.9 Eq. 16):**
Does there exist a rational margin `δ = numDelta / denDelta < 1/2` bounding the empirical fraction
of `n_t ≡ 9 (mod 32)` among dominant `n_t ≡ 1 (mod 8)` burst-ending iterates within `δ` of `1/2`
for every convergent odd starting integer `n > 2 ^ 68`? (Refuted unconditionally below.) -/
@[open_question, search_keys "A Structural Reduction of the Collatz Conjecture to One-Bit Orbit Mixing" "Edward Y. Chang" "arXiv:2603.25753" "burst-ending times" "one-bit orbit mixing"]
def ChangDominantModThirtyTwoBurstEndBalanceQuestion : Prop :=
  ChangOneBitBurstEndBalanceStatement

/-- Unconditional refutation of `ChangDominantModThirtyTwoBurstEndBalanceQuestion`. -/
theorem changDominantModThirtyTwoBurstEndBalanceQuestion_refuted :
    ¬ ChangDominantModThirtyTwoBurstEndBalanceQuestion :=
  not_changOneBitBurstEndBalanceStatement

/-- **Chang's All-Depth Map Balance and Mod-`32` Dominant-Class Dichotomy Theorem:**
Every dominant `n ≡ 1 (mod 8)` burst-ending iterate splits exclusively along bit `4` (`25 mod 32`
into short gap starts `3 mod 8` vs `9 mod 32` into long gap starts `7 mod 8`), depth-determined
burst-ending transitions are invariant under `+ 2^depth` lifts, and for every `depth ≥ 5` the
`2^(depth - 3) - 1` depth-determined gap-producing burst residues modulo `2^depth` split with
exact discrepancy `1` and parity alternation between `3 (mod 8)` and `7 (mod 8)`. -/
@[open_question, search_keys "Map Balance Theorem" "Edward Y. Chang" "arXiv:2603.25753" "Collatz burst-gap residues" "mod 32 bit 4 bottleneck"]
def ChangAllDepthMapBalanceAndParityAlternationSettlement : Prop :=
  (∀ n : ℕ,
    (n % 32 = 9 →
      syracuseStep n % 8 = 7 ∧
      isGapOdd (syracuseStep n) = true ∧
      isGapOdd (syracuseStep (syracuseStep n)) = true) ∧
    (n % 32 = 25 →
      syracuseStep n % 8 = 3 ∧
      isGapOdd (syracuseStep n) = true ∧
      isBurstOdd (syracuseStep (syracuseStep n)) = true)) ∧
  (∀ {r depth : ℕ}, syracuseHalving r + 2 ≤ depth →
    ∀ lift : ℕ,
      syracuseHalving (r + 2 ^ depth * lift) = syracuseHalving r ∧
      syracuseStep (r + 2 ^ depth * lift) % 4 = syracuseStep r % 4 ∧
      (syracuseHalving r + 3 ≤ depth →
        syracuseStep (r + 2 ^ depth * lift) % 8 = syracuseStep r % 8)) ∧
  (∀ depth : ℕ, 5 ≤ depth →
    (depthGapBurstResidues depth).card = 2 ^ (depth - 3) - 1 ∧
    ((depthShortGapResidues depth).card : ℤ) - ((depthLongGapResidues depth).card : ℤ) =
      if depth % 2 = 1 then 1 else -1)

/-- Unconditional proof of `ChangAllDepthMapBalanceAndParityAlternationSettlement`. -/
theorem changAllDepthMapBalanceAndParityAlternationSettlement_proved :
    ChangAllDepthMapBalanceAndParityAlternationSettlement :=
  ⟨dominantClass_gap_dichotomy,
    fun hBound => burstEnd_lift_invariance hBound,
    fun _ hDepth => mapBalance_all_depths hDepth⟩

/-- **Dual-Polarity Convergent Extremes, Two-Sided `3`-Adic Exponent Bracket, and Floor-Sustained
Diophantine Collapse Theorem:**
For every starting threshold `minStart` and burst-end count `minBurstEnds`, genuinely convergent
odd Syracuse orbits reaching `1` realize both extreme bit-`4` empirical ratios `0` (all dominant
burst ends `≡ 25 mod 32`) and `1` (all dominant burst ends `≡ 9 mod 32`) via two-sided `3`-adic
exponent bracketing `minExp ≤ exp < minExp + 2 * 3^(k - 1)`; moreover, any odd orbit sustaining
its initial floor `n ≤ S^t(n)` across `t ≤ steps` obeys
`2 ^ V_steps(n) * n ^ steps ≤ (3 * n + 1) ^ steps` and collapses to `n = 1` whenever
`2 * steps ≤ V_steps(n)`. -/
@[open_question, search_keys "Edward Y. Chang" "arXiv:2603.25753" "Collatz counterexample one-bit mixing" "Syracuse halving aperture" "3-adic Hensel lifting Collatz"]
def ChangDualPolarityConvergentExtremesAndApertureSettlement : Prop :=
  (∀ {a b : ℕ}, a % 3 ≠ 0 → b % 3 ≠ 0 →
    ∀ k minExp : ℕ, 1 ≤ k →
      ∃ exp : ℕ, minExp ≤ exp ∧ exp < minExp + 2 * 3 ^ (k - 1) ∧ 3 ^ k ∣ a * 2 ^ exp + b) ∧
  (∀ minStart minBurstEnds : ℕ,
    ∃ n stopStep : ℕ,
      minStart < n ∧ n % 2 = 1 ∧ syracuseOrbit n stopStep = 1 ∧
      (∀ t < stopStep, 1 < syracuseOrbit n t) ∧
      minBurstEnds ≤ (dominantModThirtyTwoBurstEnds n stopStep).card ∧
      1 ≤ (dominantModThirtyTwoBurstEnds n stopStep).card ∧
      orbitBurstEndSteps n stopStep = dominantModThirtyTwoBurstEnds n stopStep ∧
      longGapNineModThirtyTwoBurstEnds n stopStep = ∅) ∧
  (∀ minStart minBurstEnds : ℕ,
    ∃ n stopStep : ℕ,
      minStart < n ∧ n % 2 = 1 ∧ syracuseOrbit n stopStep = 1 ∧
      (∀ t < stopStep, 1 < syracuseOrbit n t) ∧
      minBurstEnds ≤ (dominantModThirtyTwoBurstEnds n stopStep).card ∧
      1 ≤ (dominantModThirtyTwoBurstEnds n stopStep).card ∧
      orbitBurstEndSteps n stopStep = dominantModThirtyTwoBurstEnds n stopStep ∧
      longGapNineModThirtyTwoBurstEnds n stopStep =
        dominantModThirtyTwoBurstEnds n stopStep) ∧
  (∀ {n steps : ℕ}, 1 ≤ n → (∀ t ≤ steps, n ≤ syracuseOrbit n t) →
    2 ^ cumulativeHalvings n steps * n ^ steps ≤ (3 * n + 1) ^ steps ∧
    (1 ≤ steps → 2 * steps ≤ cumulativeHalvings n steps → n = 1))

/-- Unconditional proof of `ChangDualPolarityConvergentExtremesAndApertureSettlement`. -/
theorem changDualPolarityConvergentExtremesAndApertureSettlement_proved :
    ChangDualPolarityConvergentExtremesAndApertureSettlement :=
  ⟨fun ha hb => exists_twoSided_pow_two_linear_mod_three_pow ha hb,
    exists_convergent_all_twentyFive_burstEnd_orbit,
    exists_convergent_all_nine_burstEnd_orbit,
    fun hPos hFloor =>
      ⟨floorSustained_syracuse_upper_aperture hPos (fun t ht => hFloor t (le_of_lt ht))
        (hFloor _ (le_refl _)),
       fun hSteps hHalv => floorSustained_double_halving_collapses_to_one hPos hSteps hFloor hHalv⟩⟩

/-- **Rozier–Terracol Dyadic Paradoxical Cascade and Equivalent Bounded-Horizon Collapse:**
Powers `3^oddSteps / 2^totalSteps` accumulate arbitrarily close to `1` from below
(`marginM / (marginM + 1) ≤ 3^oddSteps / 2^totalSteps < 1`), every `n ≥ 2` with infinite stopping
time generates paradoxical trajectories `(2^dyadicExp * n, steps)` of arbitrarily large horizon
`steps ≥ minSteps`, boundedness of paradoxical trajectory lengths is equivalent to finiteness of
paradoxical pairs (`start ≤ 3 ^ steps`), and either equivalent hypothesis implies
`CollatzConjectureStatement`. -/
@[open_question, search_keys "Paradoxical behavior in Collatz sequences" "Rozier Terracol" "arXiv:2502.00948" "infinite stopping time" "one-sided accumulation powers of two and three"]
def RozierTerracolDyadicCascadeAndBoundedHorizonCollapseSettlement : Prop :=
  (∀ marginM minOddSteps : ℕ, 1 ≤ marginM →
    ∃ oddSteps totalSteps : ℕ,
      minOddSteps ≤ oddSteps ∧ 1 ≤ oddSteps ∧ 1 ≤ totalSteps ∧
      3 ^ oddSteps < 2 ^ totalSteps ∧
      marginM * 2 ^ totalSteps ≤ (marginM + 1) * 3 ^ oddSteps) ∧
  (∀ {n : ℕ}, 2 ≤ n → HasInfiniteStoppingTime n →
    ∀ minSteps : ℕ, ∃ dyadicExp steps : ℕ,
      minSteps ≤ steps ∧ IsParadoxicalAccelTrajectory (2 ^ dyadicExp * n) steps) ∧
  (CollatzBoundedParadoxicalHorizonQuestion ↔ RozierTerracolParadoxicalFinitenessQuestion) ∧
  (CollatzBoundedParadoxicalHorizonQuestion → CollatzConjectureStatement) ∧
  (RozierTerracolParadoxicalFinitenessQuestion → CollatzConjectureStatement)

/-- Unconditional proof of `RozierTerracolDyadicCascadeAndBoundedHorizonCollapseSettlement`. -/
theorem rozierTerracolDyadicCascadeAndBoundedHorizonCollapseSettlement_proved :
    RozierTerracolDyadicCascadeAndBoundedHorizonCollapseSettlement :=
  ⟨exists_arbitrarily_large_pow_three_just_below_pow_two,
    fun hn hInf => infinite_paradoxicalTrajectories_of_infiniteStoppingTime hn hInf,
    bounded_paradoxical_horizon_iff_finite_paradoxicalTrajectories,
    collatzConjecture_of_bounded_paradoxical_length,
    collatzConjecture_of_finite_paradoxicalTrajectories⟩

/-- **Five-Way Collatz Structural Equivalence and Global Small-Parameter Paradoxical Thresholds:**
Unifies `CollatzConjectureStatement`, Terras finite stopping times, absence of dyadic paradoxical
cascades, Chang's repaired Syracuse valuation-reserve horizon, and absence of floor-sustained
subcritical odd Syracuse orbits, while proving unconditionally that `steps = 8` is the minimum
paradoxical trajectory length with exact starting set `{7, 9, 18, 19, 25}` and that no paradoxical
trajectory of any length has `≤ 4` odd steps. -/
@[open_question, search_keys "Collatz conjecture equivalences" "Terras stopping time" "paradoxical Collatz minimum length" "Rozier Terracol" "Syracuse affine remainder"]
def CollatzFiveWayStructuralEquivalenceAndParadoxicalThresholdsSettlement : Prop :=
  ((CollatzConjectureStatement ↔ ∀ n : ℕ, 2 ≤ n → HasFiniteStoppingTime n) ∧
    ((∀ n : ℕ, 2 ≤ n → HasFiniteStoppingTime n) ↔
      ¬ ∃ n : ℕ, 2 ≤ n ∧ HasInfiniteStoppingTime n ∧
        ∀ minSteps : ℕ, ∃ dyadicExp steps : ℕ,
          minSteps ≤ steps ∧ IsParadoxicalAccelTrajectory (2 ^ dyadicExp * n) steps) ∧
    (CollatzConjectureStatement ↔
      ∀ n : ℕ, 1 < n → n % 2 = 1 →
        ∃ steps : ℕ, 1 ≤ steps ∧
          3 ^ steps * n + syracuseAffineRemainder n steps <
            2 ^ cumulativeHalvings n steps * n) ∧
    (CollatzConjectureStatement ↔
      ¬ ∃ n : ℕ, 1 < n ∧ n % 2 = 1 ∧
        ∀ steps : ℕ,
          n ≤ syracuseOrbit n steps ∧
          2 ^ cumulativeHalvings n steps * n ^ steps ≤ (3 * n + 1) ^ steps)) ∧
  (∀ start steps : ℕ, steps < 8 → ¬ IsParadoxicalAccelTrajectory start steps) ∧
  (∀ start : ℕ,
    IsParadoxicalAccelTrajectory start 8 ↔ start ∈ ({7, 9, 18, 19, 25} : Finset ℕ)) ∧
  (∀ start steps : ℕ, accelOddCount start steps ≤ 4 →
    ¬ IsParadoxicalAccelTrajectory start steps)

/-- Unconditional proof of `CollatzFiveWayStructuralEquivalenceAndParadoxicalThresholdsSettlement`. -/
theorem collatzFiveWayStructuralEquivalenceAndParadoxicalThresholdsSettlement_proved :
    CollatzFiveWayStructuralEquivalenceAndParadoxicalThresholdsSettlement :=
  ⟨collatzConjecture_fiveWay_equivalence,
    not_isParadoxicalAccelTrajectory_lt_eight,
    isParadoxicalAccelTrajectory_eight_iff,
    not_isParadoxicalAccelTrajectory_of_oddCount_le_four⟩

end CollatzBurstMixingAndParadoxicalCollapse
