import Mathlib.Data.Set.Finite.Basic
import TruthMines.Frontier
import TruthMines.CollatzBurstMixingAndParadoxicalCollapse.OneBitMixingRefutationAndTailRepair

/-!
# Collatz burst mixing and map balance

The one-bit orbit-mixing claim fails even for convergent odd starts. The exact
valuation-reserve criterion remains equivalent to global convergence.

## Open frontier questions
* `CollatzGlobalConvergenceQuestion`: every positive integer `n ≥ 1` reaches `1` under iterated
  application of `standardCollatz`.
* `RozierTerracolParadoxicalFinitenessQuestion`: Rozier and Terracol's finiteness conjecture that
  only finitely many pairs `(start, steps)` satisfy `IsParadoxicalAccelTrajectory start steps`.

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
      minBurstEnds ≤ (dominantMod32BurstEnds n stopStep).card ∧
      1 ≤ (dominantMod32BurstEnds n stopStep).card ∧
      orbitBurstEndSteps n stopStep = dominantMod32BurstEnds n stopStep ∧
      longGap9Mod32BurstEnds n stopStep = ∅) ∧
  (∀ minStart minBurstEnds : ℕ,
    ∃ n stopStep : ℕ,
      minStart < n ∧ n % 2 = 1 ∧ syracuseOrbit n stopStep = 1 ∧
      (∀ t < stopStep, 1 < syracuseOrbit n t) ∧
      minBurstEnds ≤ (dominantMod32BurstEnds n stopStep).card ∧
      1 ≤ (dominantMod32BurstEnds n stopStep).card ∧
      orbitBurstEndSteps n stopStep = dominantMod32BurstEnds n stopStep ∧
      longGap9Mod32BurstEnds n stopStep =
        dominantMod32BurstEnds n stopStep) ∧
  (∀ {n steps : ℕ}, 1 ≤ n → (∀ t ≤ steps, n ≤ syracuseOrbit n t) →
    2 ^ cumulativeHalvings n steps * n ^ steps ≤ (3 * n + 1) ^ steps ∧
    (1 ≤ steps → 2 * steps ≤ cumulativeHalvings n steps → n = 1))

/-- Unconditional proof of `ChangDualPolarityConvergentExtremesAndApertureSettlement`. -/
theorem changDualPolarityConvergentExtremesAndApertureSettlement_proved :
    ChangDualPolarityConvergentExtremesAndApertureSettlement :=
  ⟨fun ha hb => exists_twoSided_pow_two_linear_mod_3_pow ha hb,
    exists_convergent_all_25_burstEnd_orbit,
    exists_convergent_all_9_burstEnd_orbit,
    fun hPos hFloor =>
      ⟨floorSustained_syracuse_upper_aperture hPos (fun t ht => hFloor t (le_of_lt ht))
        (hFloor _ (le_refl _)),
       fun hSteps hHalv => floorSustained_double_halving_collapses_to_one hPos hSteps hFloor hHalv⟩⟩

end CollatzBurstMixingAndParadoxicalCollapse
