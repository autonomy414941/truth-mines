module

public import TruthMines.Results.MahlerPeriods.ReadSteps
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Relations

/-!
# Real numbers with low digit complexity

For the uniform bound the same sampling works for every number in
every base. For a bound on a subsequence we concentrate the filter
on those lengths.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

open Core.NumberTheory.Transcendence Filter
open scoped Filter

/-- Within the approximation field, algebraicity over curve periods
forces algebraicity over the rationals. -/
theorem algebraic_of_mem [Sampling] {z : ℂ} (ha : z ∈ approximationField)
    (hz : IsAlgebraic Curves.periodField z) : z ∈ qbar := by
  have ht : IsAlgebraic qbar z := by
    by_contra he
    exact period_transcendental ha he hz
  exact mem_algebraicClosure_iff.mpr (ht.restrictScalars ℚ)

namespace Digits

export TruthMines.Core.Combinatorics.Words (LinearBound)

variable {b K : ℕ} {x : ℝ}

theorem prefix_identity (b : ℕ) (x : ℝ) :
    (rest b x 0 : ℂ) + (⌊x⌋ : ℂ) = x := by
  have hr : rest b x 0 = Int.fract x := by simp [rest, tail]
  rw [hr, ← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]

private theorem represent_tail [Sampling] (F : IntermediateField ℚ ℂ) (hb : 1 < b)
    (h : ∀ᶠ n in along, complexity b x (4 * n) ≤ K * n) :
    Representable (rest b x 0) F := by
  obtain ⟨z, hz, he⟩ := read_tail F (K := K) (y := fun _ => x) hb h (fun _ => 0)
  refine ⟨Channels b K, inferInstance, z, hz, {⟨b, hb⟩}, 1, ?_⟩
  intro w
  exact he w

theorem represent_of_few_words [Sampling] (F : IntermediateField ℚ ℂ) (hb : 1 < b)
    (h : ∀ᶠ n in along, complexity b x (4 * n) ≤ K * n) :
    Representable (x : ℂ) F := by
  rw [← prefix_identity b x]
  exact (represent_tail F hb h).add (Representable.of_field (⌊x⌋ : F))

theorem mem_of_few_words [Sampling] (hb : 1 < b)
    (h : ∀ᶠ n in along, complexity b x (4 * n) ≤ K * n) :
    (x : ℂ) ∈ approximationField :=
  (represent_of_few_words qbar hb h).mem

end Digits

end TruthMines.MahlerPeriods
