module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.LinearCombination

/-!
# Two scalar entropy bounds for the erasure channel
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureMAC

open Finset Function Real
open scoped Classical

variable {x a : ℝ}

theorem log_two_lower : 2/3 ≤ log 2 := by
  have hh := le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1)
  norm_num at hh
  exact hh

theorem tangent (hx : 0 ≤ x) (ha : 0 < a) :
    negMulLog x ≤ a - x * (1 + log a) := by
  have hh := self_sub_one_le_mul_log (div_nonneg hx ha.le)
  rcases hx.eq_or_lt with he|hp
  · subst x
    simpa using ha.le
  rw [log_div hp.ne' ha.ne'] at hh
  unfold negMulLog
  have hh' := mul_le_mul_of_nonneg_left hh ha.le
  field_simp at hh'
  linarith

/-- The gap to the tangent at 1 is at least half the squared distance
on the entire unit interval. -/
theorem quadratic (hx : 0 ≤ x) (hu : x ≤ 1) :
    (x^2-1)/2 ≤ x * log x := by
  let f (z : ℝ) := z * log z - z^2/2
  have ha : AntitoneOn f (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun t ↦ log t + 1 - t) (f := f)
      ((continuous_mul_log.sub (by fun_prop : Continuous (fun t : ℝ ↦ t^2/2))).continuousOn)
      ?_ ?_ <;> rw [interior_Icc]
    · intro t ht
      have hh := (hasDerivAt_mul_log ht.1.ne').sub
        (((hasDerivAt_id' t).pow 2).div_const 2)
      convert hh.hasDerivWithinAt using 1
      norm_num
    · intro t ht
      linarith [log_le_sub_one_of_pos ht.1]
  have hi := ha (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hx,hu⟩) (Set.right_mem_Icc.mpr zero_le_one) hu
  simp only [f,log_one] at hi
  linarith

theorem scaled_quadratic (hx : 0 < x) (ha : x ≤ a) :
    2 * a * x * (log a - log x) ≤ a^2 - x^2 := by
  have hp := hx.trans_le ha
  have hh := quadratic (div_nonneg hx.le hp.le) ((div_le_one hp).mpr ha)
  rw [log_div hx.ne' hp.ne'] at hh
  field_simp at hh
  linarith

theorem scaled_linear (hx : 0 < x) (ha : 0 < a) :
    x * (log a - log x) ≤ a-x := by
  have hh := log_le_sub_one_of_pos (div_pos ha hx)
  rw [log_div ha.ne' hx.ne'] at hh
  field_simp at hh
  linarith

end TruthMines.Results.ErasureMAC
