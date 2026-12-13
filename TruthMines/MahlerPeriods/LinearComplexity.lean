module

public import TruthMines.MahlerPeriods.ReadSteps
public import TruthMines.MahlerPeriods.Relations

/-!
# Real numbers with low digit complexity

For the uniform bound the same sampling works for every number in
every base. For a bound on a subsequence we concentrate the filter
on those lengths.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter
open scoped Filter

theorem sampling_of_frequently {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n) :
    ∃ _ : Sampling, ∀ᶠ n in along, p n := by
  let f := (atTop : Filter ℕ) ⊓ 𝓟 {n | p n}
  have hf : f.NeBot := frequently_iff_neBot.mp hp
  refine ⟨⟨Ultrafilter.of f, (Ultrafilter.of_le f).trans inf_le_left⟩, ?_⟩
  exact ((Ultrafilter.of_le f).trans inf_le_right) (mem_principal_self _)

/-- Within the approximation field, algebraicity over curve periods
forces algebraicity over the rationals. -/
theorem algebraic_of_mem [Sampling] {z : ℂ} (ha : z ∈ approximationField)
    (hz : IsAlgebraic Curves.periodField z) : z ∈ qbar := by
  have ht : IsAlgebraic qbar z := by
    by_contra he
    exact period_transcendental ha he hz
  exact mem_algebraicClosure_iff.mpr (ht.restrictScalars ℚ)

namespace Digits

variable {b K : ℕ} {x : ℝ}

theorem prefix_identity (b : ℕ) (x : ℝ) :
    (rest b x 0 : ℂ) + (⌊x⌋ : ℂ) = x := by
  have hr : rest b x 0 = Int.fract x := by simp [rest, tail]
  rw [hr, ← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]

private theorem represent_tail [Sampling] (hb : 1 < b)
    (h : ∀ᶠ n in along, complexity b x (4 * n) ≤ K * n) :
    Representable (rest b x 0) := by
  obtain ⟨z, hz, he⟩ := read_tail (K := K) (y := fun _ => x) hb h (fun _ => 0)
  refine ⟨Channels b K, inferInstance, z, hz, {⟨b, hb⟩}, 1, ?_⟩
  intro w
  exact he w

theorem mem_of_few_words [Sampling] (hb : 1 < b)
    (h : ∀ᶠ n in along, complexity b x (4 * n) ≤ K * n) :
    (x : ℂ) ∈ approximationField := by
  rw [← prefix_identity b x]
  exact approximationField.add_mem (represent_tail hb h).mem (approximationField.intCast_mem _)

/-- Linear complexity in base b with a specified constant K. -/
def LinearBound (b : ℕ) (x : ℝ) (K : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → complexity b x n ≤ K * n

end Digits

end TruthMines.MahlerPeriods
