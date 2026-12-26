module

public import TruthMines.Results.SphericalSlicing.Statement
public import TruthMines.Results.SphericalSlicing.Slab

/-!
# Mean separation by a random diameter
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sign_difference (s t : ℝ) : |Real.sign s - Real.sign t| ≤ 2 := by
  linarith [abs_sub (Real.sign s) (Real.sign t), sign_bound s, sign_bound t]

private lemma sign_equal {s t : ℝ} (h : |s-t| < |s+t|) : Real.sign s = Real.sign t := by
  have hp : 0 < s*t := by
    have H := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs, sq_abs] at H
    nlinarith
  rcases mul_pos_iff.mp hp with h|h
  · rw [Real.sign_of_pos h.1, Real.sign_of_pos h.2]
  · rw [Real.sign_of_neg h.1, Real.sign_of_neg h.2]

local notation "η" => NormedSpace.normalize

private lemma sign_strip {x y : E} (h : 1 ≤ ‖x+y‖) (w : E) :
    |Real.sign ⟪x,w⟫ - Real.sign ⟪y,w⟫| ≤ 2 * strip ⟪x-y,w⟫ ⟪η (x+y),w⟫ := by
  have hp : 0 < ‖x+y‖ := by linarith
  rw [strip, inner_sub_left]
  split_ifs with hs
  · rw [mul_one]; exact sign_difference ..
  · have H : |⟪x,w⟫ - ⟪y,w⟫| < |⟪x,w⟫ + ⟪y,w⟫| := by
      refine (lt_of_not_ge hs).trans_le ?_
      rw [NormedSpace.normalize, real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hp),
        inner_add_left]
      exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h)
    simp [sign_equal H]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

lemma signCost_pos : 0 < signCost := by unfold signCost; linarith [moment_pos]

theorem sign_separation {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (∫ w, |Real.sign ⟪x,w⟫ - Real.sign ⟪y,w⟫| ∂γ) ≤ signCost * ‖x-y‖ := by
  by_cases h : 1 ≤ ‖x+y‖
  · have hv : x+y ≠ 0 := norm_pos_iff.mp (by linarith)
    have ho : ⟪x-y,η (x+y)⟫ = 0 := by
      rw [NormedSpace.normalize, real_inner_smul_right, inner_sub_left, inner_add_right,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm x y, hx, hy]
      ring
    let f (w : E) := strip ⟪x-y,w⟫ ⟪η (x+y),w⟫
    have hi : Integrable f γ := by
      refine int_bounded (strip_measurable.comp (by fun_prop :
        Measurable fun w => (⟪x-y,w⟫, ⟪η (x+y),w⟫))) (K := 1) (fun w => ?_)
      change |strip _ _| ≤ _
      rcases strip_value ⟪x-y,w⟫ ⟪η (x+y),w⟫ with he|he <;> simp [he]
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (hi.const_mul 2) (ae_of_all _ (sign_strip h))).trans ?_
    rw [integral_const_mul, signCost]
    exact (mul_le_mul_of_nonneg_left (strip_average (NormedSpace.norm_normalize hv) ho)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith [norm_nonneg (x-y)])
  · have hl : 1 ≤ ‖x-y‖ := by
      have H := norm_add_le (x+y) (x-y)
      rw [show x+y+(x-y) = (2:ℝ) • x by module, norm_smul, hx, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 2)] at H
      linarith
    have H := integral_mono_of_nonneg (μ := γ)
      (f := fun w => |Real.sign ⟪x,w⟫ - Real.sign ⟪y,w⟫|)
      (ae_of_all _ fun _ => abs_nonneg _) (integrable_const 2)
      (ae_of_all _ fun _ => sign_difference ..)
    simp only [integral_const, probReal_univ, one_smul] at H
    exact H.trans (le_trans (by unfold signCost; linarith [moment_pos])
      (le_mul_of_one_le_right signCost_pos.le hl))

end TruthMines.SphericalSlicing
