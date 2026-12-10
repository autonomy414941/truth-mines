import TruthMines.ShannonCapacitySevenCycle.GrammarSoundness
import TruthMines.ShannonCapacitySevenCycle.SevenHundredRootValid

/-!
# Closed Root Lower Bound for the Shannon Capacity of the Seven-Cycle (`Θ(C₇)`)

Instantiates `shannonCapacity_gt_of_indepSet` (via `shannonCapacity_sevenCycle_gt_of_validShape`)
with the explicit `700`-coordinate independent word set `S : Finset (Fin 700 → Fin 7)` denoted by
state `0` of root shape `SevenHundredRoot` (global shape `59` of the cross-decomposition grammar),
establishing purely inside Lean's kernel:

1. `flatWordSet_reparenthesization_eq`: associative re-parenthesization `(A · B) · C = A · (B · C)`
   preserves the exact concatenated flat word set in `Finset (Fin d → Fin 7)`.
2. `exists_sevenCycle_sevenHundred_indepSet`: existence of a finite independent set in
   `strongPower (SimpleGraph.cycleGraph 7) 700` of exact `360`-digit cardinality `M`.
3. `shannonCapacity_sevenCycle_gt_crossDecomposition`:
   `3258840783182449645800016987965 / 10^30 < shannonCapacity (SimpleGraph.cycleGraph 7)`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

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

/-- Associative re-parenthesization `(A · B) · C = A · (B · C)` preserves the exact flat
concatenated word set in `Finset (Fin d → Fin 7)` (such as `(35 + 5) + 5 = 35 + (5 + 5) = 55`
in `U55` and `(10 + 5) + 5 = 10 + (5 + 5) = 20` in `U80`). -/
theorem flatWordSet_reparenthesization_eq {d₁ d₂ d₃ d₁₂ d₂₃ d : ℕ}
    (h₁₂ : d₁ + d₂ = d₁₂) (h₂₃ : d₂ + d₃ = d₂₃)
    (hL : d₁₂ + d₃ = d) (hR : d₁ + d₂₃ = d)
    (A : Finset (Fin d₁ → Fin 7)) (B : Finset (Fin d₂ → Fin 7))
    (C : Finset (Fin d₃ → Fin 7)) :
    (((A ×ˢ B).map ⟨fun uv => castWord h₁₂ (concatWords uv.1 uv.2),
        (castWord_injective h₁₂).comp concatWords_injective⟩) ×ˢ C).map
      ⟨fun uw => castWord hL (concatWords uw.1 uw.2),
        (castWord_injective hL).comp concatWords_injective⟩ =
    (A ×ˢ ((B ×ˢ C).map ⟨fun vw => castWord h₂₃ (concatWords vw.1 vw.2),
        (castWord_injective h₂₃).comp concatWords_injective⟩)).map
      ⟨fun uvw => castWord hR (concatWords uvw.1 uvw.2),
        (castWord_injective hR).comp concatWords_injective⟩ := by
  ext x
  simp only [Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨_, w⟩, ⟨⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hw⟩, rfl⟩
    exact ⟨⟨u, _⟩, ⟨hu, ⟨v, w⟩, ⟨hv, hw⟩, rfl⟩,
      (castWord_concatWords_assoc h₁₂ h₂₃ hL hR u v w).symm⟩
  · rintro ⟨⟨u, _⟩, ⟨hu, ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩⟩, rfl⟩
    exact ⟨⟨_, w⟩, ⟨⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hw⟩,
      castWord_concatWords_assoc h₁₂ h₂₃ hL hR u v w⟩

theorem sevenHundredRoot_stateZero_size :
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

theorem sevenCycle_sevenHundred_indepNum_ge :
    crossDecompositionCodeCardinality ≤
      (strongPower (SimpleGraph.cycleGraph 7) 700).indepNum := by
  rcases exists_sevenCycle_sevenHundred_indepSet with ⟨S, hInd, hCard⟩
  rw [← hCard]
  exact hInd.card_le_indepNum

theorem crossDecomposition_lower_pow_lt :
    crossDecompositionLowerNumerator ^ 700 <
      crossDecompositionDecimalScale ^ 700 * crossDecompositionCodeCardinality := by
  decide +kernel

theorem crossDecomposition_upper_pow_gt :
    crossDecompositionDecimalScale ^ 700 * crossDecompositionCodeCardinality <
      (crossDecompositionLowerNumerator + 1) ^ 700 := by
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

/-- Strict improvement over the earlier rectangle-repacking `30`-decimal lower endpoint. -/
theorem shannonCapacity_sevenCycle_gt_rectangleRepackingRecord :
    (3258840763059353409471577589461 : ℝ) / (10 : ℝ) ^ 30 <
      shannonCapacity (SimpleGraph.cycleGraph 7) := by
  have hStep :
      (3258840763059353409471577589461 : ℝ) / (10 : ℝ) ^ 30 <
        (3258840783182449645800016987965 : ℝ) / (10 : ℝ) ^ 30 := by
    norm_num
  exact lt_trans hStep shannonCapacity_sevenCycle_gt_crossDecomposition

/-- Strict improvement over Ahmed's `700`-coordinate `30`-decimal lower endpoint. -/
theorem shannonCapacity_sevenCycle_gt_ahmedRecord :
    (3258840749111019675776102925275 : ℝ) / (10 : ℝ) ^ 30 <
      shannonCapacity (SimpleGraph.cycleGraph 7) := by
  have hStep :
      (3258840749111019675776102925275 : ℝ) / (10 : ℝ) ^ 30 <
        (3258840783182449645800016987965 : ℝ) / (10 : ℝ) ^ 30 := by
    norm_num
  exact lt_trans hStep shannonCapacity_sevenCycle_gt_crossDecomposition

end TruthMines.ShannonCapacitySevenCycle
