module

public import TruthMines.Results.PositiveTwists.Vertical

/-! # Horizontal control in the whole plane by reflection -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Growth

open scoped Classical

variable {q : ℕ} {s z : ℂ} {ℓ : Nat.Primes}

open Native Infinity

variable {Q : Quadratic ℓ} {b : ℕ} {U a : ℝ} {move : Bool}
variable {V : Nat.Primes → Multiset ℂ} {Y : Idx ℓ → ℂ → ℂ}

variable (h : Model Q b U a move V Y) (i : Idx ℓ)

theorem reflect_shift (x : ℝ) :
    gauge (1-x) ≤ 2 * (1+Real.log 2) * gauge x := by
  apply gauge_scale (by norm_num)
  linarith [abs_sub 1 x, abs_one (α := ℝ), abs_nonneg x]

include h

theorem right (hb : 7 ≤ b) : Bound (fun s => ‖result Q Y i s‖) := by
  obtain ⟨K,n,hv⟩ := vertical h i
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 3).exists_bound_of_continuousOn
    (result_diff h i).continuous.continuousOn
  have hfar := product_bound hb U i (rightCost i V) 2
  have hhigh := product_bound hb U i K n
  apply (Bound.constant C).alt (w := fun s => ‖result Q Y i s‖)
    (g := fun s => max (rightCost i V * (1+‖s‖)^2 * ‖i.1.arch b U i.2 s‖)
      (K * (1+‖s‖)^n * ‖i.1.arch b U i.2 s‖))
  · apply hfar.alt hhigh
    intro s _
    exact (le_total _ _).imp (fun h => max_le le_rfl h) (fun h => max_le h le_rfl)
  intro s hs
  by_cases hr : 2 ≤ s.re
  · exact .inr ((far_right h i hr).trans (le_max_left _ _))
  by_cases ht : 1 ≤ |s.im|
  · exact .inr ((hv s hs ht).trans (le_max_right _ _))
  left
  apply hC
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_pos (by linarith : 0 < s.re)]
  linarith

theorem order (hb : 7 ≤ b) :
    ∃ K : ℝ, ∀ s, ‖result Q Y i s‖ ≤ Real.exp
      (K * (1 + |s.re|) * (1 + Real.log (1 + |s.re|))) := by
  obtain ⟨A,hA,ha⟩ := right h i hb
  obtain ⟨B,hB,hb'⟩ := right h (turn i) hb
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨A+B*(2*(1+Real.log 2)), ?_⟩
  intro s
  rw [mul_assoc]
  rcases le_total (1/2) s.re with hs|hs
  · exact (ha s hs).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (gauge_pos _).le))
  rw [functional i h, norm_mul, target_unit, one_mul]
  refine (hb' (1-s) (by rw [sub_re, one_re]; linarith)).trans (Real.exp_le_exp.mpr ?_)
  rw [sub_re, one_re]
  have hh := mul_le_mul_of_nonneg_left (reflect_shift s.re) hB
  rw [← mul_assoc B] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (gauge_pos _).le)

end Growth

end TruthMines.Results.PositiveTwists
