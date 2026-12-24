module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Tactic.Linarith

/-!
# Choosing a common rotation away from countably many walls
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Set Cardinal

/-- Ignore coincidences that hold for every parameter. Every other
linear coincidence can be avoided simultaneously on any real interval. -/
theorem avoid {ι : Type*} [Countable ι] (f g : ι → ℝ)
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ i, f i + t * g i = 0 → f i = 0 ∧ g i = 0 := by
  let bad (i : ι) : Set ℝ := {t | f i + t * g i = 0 ∧ g i ≠ 0}
  have small (i : ι) : (bad i).Countable := by
    apply Set.Subsingleton.countable
    intro x hx y hy
    exact mul_right_cancel₀ hx.2 (add_left_cancel (hx.1.trans hy.1.symm))
  have hm : ¬ Ioo a b ⊆ ⋃ i, bad i := by
    intro h
    have h' := ((countable_iUnion small).mono h).le_aleph0
    rw [mk_Ioo_real hab] at h'
    exact aleph0_lt_continuum.not_ge h'
  obtain ⟨t, ht, h⟩ := Set.not_subset.mp hm
  refine ⟨t, ht, fun i he => ?_⟩
  have hg : g i = 0 := by
    by_contra hn
    exact h (Set.mem_iUnion_of_mem i (show t ∈ bad i from ⟨he, hn⟩))
  exact ⟨by simpa [hg] using he, hg⟩

theorem avoid_disc {ι : Type*} [Countable ι] (f g : ι → ℝ)
    {r : ℝ} (hr : r < 1) :
    ∃ t : ℝ, r + t ^ 2 < 1 ∧ ∀ i, f i + t * g i = 0 → f i = 0 ∧ g i = 0 := by
  obtain ⟨t, ⟨ht, ht'⟩, h⟩ := avoid f g (show 0 < (1 - r) / (2 + (1 - r)) by
    have := sub_pos.mpr hr
    exact div_pos this (by linarith))
  have ht'' := (lt_div_iff₀ (show (0 : ℝ) < 2 + (1 - r) by linarith)).mp ht'
  have small : t < 1 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_pos.mpr hr).le]
  refine ⟨t, ?_, h⟩
  nlinarith [mul_pos ht (sub_pos.mpr hr), mul_pos ht (sub_pos.mpr small)]

end

end TruthMines.OddRotation
