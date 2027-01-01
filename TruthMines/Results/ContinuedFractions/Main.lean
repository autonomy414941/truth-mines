module

public import TruthMines.Results.ContinuedFractions.Disjoint
public import TruthMines.Results.ContinuedFractions.FirstRepetition
public import TruthMines.Core.NumberTheory.ContinuedFractions.Lagrange
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-!
# Complexity of continued fractions over two transcendental fields

A nonperiodic regular continued fraction with a bounded alphabet,
algebraic over either the curve-period field or the strict E-value
field, has factor complexity p(n) with p(n)/n tending to infinity.
In particular, nonperiodic automatic continued fractions are
transcendental over each field separately, in every input base.
-/

public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter MahlerPeriods Core.Combinatorics.Words Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)

variable {b q : ℕ} {d : ℕ → ℤ} {K : IntermediateField qbar ℂ}

theorem complexity_growth (hK : ProductField K) (hd : Alphabet d b)
    (hn : ¬ UltimatelyPeriodic d) (ha : IsAlgebraic K (value d : ℂ)) :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop := by
  by_contra ht
  have hm := algebraic_of_not_growth hK hd ha ht
  obtain ⟨x,hx⟩ := hd.exists_expansion
  apply ht
  have hq := (nonquadratic_iff hd).mpr hn
  rw [hx.value_eq hd] at hq
  apply (TruthMines.ContinuedFractions.Expansion.complexity_growth hx) hd _ hq
  rw [← hx.value_eq hd, CurvePeriods.mem_periodReal]
  exact Curves.periodField.algebraMap_mem (⟨_, hm⟩ : qbar)

theorem curve_complexity (hd : Alphabet d b) (hn : ¬ UltimatelyPeriodic d)
    (ha : IsAlgebraic Curves.periodField (value d : ℂ)) :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop :=
  complexity_growth curve_product hd hn ha

theorem e_complexity (hd : Alphabet d b) (hn : ¬ UltimatelyPeriodic d)
    (ha : IsAlgebraic EFunctions.eExtension (value d : ℂ)) :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop :=
  complexity_growth EFunctions.product_field hd hn ha

theorem transcendental (hK : ProductField K) (hd : Alphabet d b)
    (hn : ¬ UltimatelyPeriodic d) (hc : LinearComplexity d) :
    Transcendental K (value d : ℂ) := by
  intro ha
  obtain ⟨_,C,hC⟩ := hc
  obtain ⟨n,he,hn'⟩ := (((complexity_growth hK hd hn ha).eventually
    (eventually_gt_atTop (C : ℝ))).and (eventually_gt_atTop 0)).exists
  have h : (C : ℝ)*n < words d n := (lt_div_iff₀ (by positivity)).mp he
  exact h.not_ge (by exact_mod_cast hC n hn')

theorem automatic (hq : 1 < q) (hd : ∀ i, 1 ≤ d i) (ha : IsAutomatic q d)
    (hn : ¬ UltimatelyPeriodic d) :
    Transcendental Curves.periodField (value d : ℂ) ∧
    Transcendental EFunctions.eExtension (value d : ℂ) := by
  obtain ⟨B,hB⟩ := (ha.finite_range hq).bddAbove
  have hm : Alphabet d B.toNat := fun i =>
    ⟨hd i, (hB (Set.mem_range_self i)).trans (by omega)⟩
  have hc : LinearComplexity d := ⟨ha.finite_range hq, _, ha.words_le hq⟩
  exact ⟨transcendental curve_product hm hn hc, transcendental EFunctions.product_field hm hn hc⟩

end TruthMines.ContinuedFractions
