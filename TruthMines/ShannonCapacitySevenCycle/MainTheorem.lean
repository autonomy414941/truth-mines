import TruthMines.ShannonCapacitySevenCycle.GrammarSoundness
import TruthMines.ShannonCapacitySevenCycle.SevenHundredRootValid

/-!
# Closed Root Lower Bound for the Shannon Capacity of the Seven-Cycle (`Θ(C₇)`)

Instantiates `shannonCapacity_gt_of_indepSet` (via `shannonCapacity_sevenCycle_gt_of_validShape`)
with the explicit `700`-coordinate independent word set `S : Finset (Fin 700 → Fin 7)` denoted by
state `0` of root shape `SevenHundredRoot` (global shape `59` of the cross-decomposition grammar),
establishing purely inside Lean's kernel:

1. `exists_sevenCycle_sevenHundred_indepSet`: existence of a finite independent set in
   `strongPower (SimpleGraph.cycleGraph 7) 700` of exact `360`-digit cardinality `M`.
2. `shannonCapacity_sevenCycle_gt_crossDecomposition`:
   `3258840783182449645800016987965 / 10^30 < shannonCapacity (SimpleGraph.cycleGraph 7)`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

open TruthMines.Core.Combinatorics

/-- Exact `360`-digit cardinality `M` of the `700`-coordinate independent set denoted by state `0`
of root shape `SevenHundredRoot` (global shape `59`). -/
def crossDecompositionCodeCardinality : ℕ :=
  139379818538240381535002424963242983350576303384884272971372349870934618864508630414151293637345798599539497235102840149391287930566265575798313190365638092494542125593624567803890684074764933533302315082620223324001765115242754969561764346098898725765744187184726237629593253720350014723693565848371215527409431619231151118898765460495191670242062470811606081

/-- Strict `30`-decimal-place lower numerator `q` satisfying `q^700 < (10^30)^700 * M < (q + 1)^700`. -/
def crossDecompositionLowerNumerator : ℕ :=
  3258840783182449645800016987965

/-- Decimal denominator `p = 10^30` for the `30`-decimal-place lower endpoint `q / 10^30`. -/
def crossDecompositionDecimalScale : ℕ :=
  10 ^ 30

private theorem sevenHundredRoot_stateZero_size :
    sevenHundredRootSizes.getD 0 0 = crossDecompositionCodeCardinality := by
  decide +kernel

/-- Explicit `700`-coordinate independent set in `C₇^{\boxtimes 700}` of exact `360`-digit
cardinality `crossDecompositionCodeCardinality`, denoted by state `0` of `SevenHundredRoot`. -/
theorem exists_sevenCycle_sevenHundred_indepSet :
    ∃ S : Finset (Fin 700 → Fin 7),
      (strongPower (SimpleGraph.cycleGraph 7) 700).IsIndepSet
        (S : Set (Fin 700 → Fin 7)) ∧
      S.card = crossDecompositionCodeCardinality := by
  rcases sevenHundredRoot_valid with ⟨words, hIntra, hCard, _⟩
  refine ⟨words 0,
    isIndepSet_strongPower_of_pairwise_separated (hIntra 0 (by decide)), ?_⟩
  rw [hCard 0 (by decide), sevenHundredRoot_stateZero_size]

private theorem crossDecomposition_lower_pow_lt :
    crossDecompositionLowerNumerator ^ 700 <
      crossDecompositionDecimalScale ^ 700 * crossDecompositionCodeCardinality := by
  decide +kernel

/-- **Main Theorem**: The Shannon capacity of the seven-cycle `C₇` strictly exceeds
`3.258840783182449645800016987965 = 3258840783182449645800016987965 / 10^30`. -/
theorem shannonCapacity_sevenCycle_gt_crossDecomposition :
    (3258840783182449645800016987965 : ℝ) / (10 : ℝ) ^ 30 <
      shannonCapacity (SimpleGraph.cycleGraph 7) := by
  have hCap :
      (crossDecompositionLowerNumerator : ℝ) / (crossDecompositionDecimalScale : ℝ) <
        shannonCapacity (SimpleGraph.cycleGraph 7) :=
    shannonCapacity_sevenCycle_gt_of_validShape
      (d := 700) (nG := 1) (u0 := 0)
      (M := crossDecompositionCodeCardinality)
      (p := crossDecompositionDecimalScale)
      (q := crossDecompositionLowerNumerator)
      (by decide) (by decide) sevenHundredRoot_valid
      (le_of_eq sevenHundredRoot_stateZero_size.symm)
      (by decide) crossDecomposition_lower_pow_lt
  simpa only [crossDecompositionLowerNumerator, crossDecompositionDecimalScale,
    Nat.cast_pow, Nat.cast_ofNat] using hCap

end TruthMines.ShannonCapacitySevenCycle
