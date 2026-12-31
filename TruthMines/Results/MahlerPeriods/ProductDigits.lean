module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ProductField
public import TruthMines.Results.MahlerPeriods.ComplexityGrowth
public import TruthMines.Results.MahlerPeriods.PrefixErrors

/-!
# Digit consequences of an Archimedean product estimate

The sampling argument places any low-complexity counterexample in
the algebraic numbers. There the repetition estimate applies.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.ProductField
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling sampling_of_frequently)

open Core.NumberTheory.Transcendence MahlerPeriods.Digits Filter

variable {Kfield : IntermediateField qbar ℂ} (hK : ProductField Kfield)

include hK

private theorem algebraic_of_digits [Sampling] {z : ℂ} (ha : IsAlgebraic Kfield z)
    (h : Representable z ⊥) : z ∈ qbar :=
  hK.algebraic_of_approximation ha (FiniteRep.mem ⟨⊥, inferInstance, h⟩)

variable {b : ℕ} {x : ℝ}

theorem complexity_growth (hb : 1 < b) (hx : Irrational x)
    (ha : IsAlgebraic Kfield (x : ℂ)) :
    Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop := by
  by_contra h
  obtain ⟨K, hfreq⟩ := few_words_of_not_growth hb h
  obtain ⟨s, hs⟩ := sampling_of_frequently hfreq
  have hm := algebraic_of_digits hK ha (represent_of_few_words ⊥ hb hs)
  exact h (Digits.complexity_growth hb hx (Curves.periodField.algebraMap_mem (⟨_, hm⟩ : qbar)))

/-- Uniform separation from every length-N word with linear complexity
at all block lengths, by more than any fixed multiple of log N. -/
theorem prefix_distance (hb : 1 < b) (hx : Irrational x)
    (ha : IsAlgebraic Kfield (x : ℂ)) (K : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ → ℤ, (∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) →
      PrefixBound d N K → C * Real.log N < (distance b x d N : ℝ) := by
  filter_upwards [hamming_growth_of ⊥ hb hx (algebraic_of_digits hK ha) (K + 1) C] with N hN d hd h
  obtain ⟨y, hy, he⟩ := PrefixBound.realize h hb hd x
  rw [← he]
  exact hN _ hy

end TruthMines.MahlerPeriods.ProductField
