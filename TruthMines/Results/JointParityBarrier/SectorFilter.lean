module
public import TruthMines.Results.JointParityBarrier.Tangent
public import TruthMines.Results.JointParityBarrier.Projections
public import TruthMines.Results.JointParityBarrier.Statement.Logical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The Chebyshev filter acts by a scalar on the selected sector and contracts its complement. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


variable {H P F : E →L[ℂ] E} {u : E} {b : ℝ}

public theorem Selects.kill (h : Selects u P H F b) (x : E) : H (F x) = 0 := by
  rw [← mul_apply_eq_comp, h.zero, zero_apply]

public theorem Selects.cokill (h : Selects u P H F b) (x : E) : F (H x) = 0 := by
  have he := congrArg star h.zero
  rw [star_mul, h.proj.1, h.self, star_zero] at he
  rw [← mul_apply_eq_comp, he, zero_apply]

public theorem Selects.invariant (h : Selects u P H F b) (j : ℕ) {x : E} (hx : F x = 0) :
    F (test H b j x) = 0 := by
  have hc : Commute F H := by
    show F * H = H * F
    ext v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h.kill, h.cokill]
  rw [commute_at (test_comm hc b j), hx, map_zero]

private theorem Selects.base (h : Selects u P H F b) (hb : 0 ≤ b)
    {x : E} (hx : F x = 0) : ‖test H b 0 x‖ ≤ ‖x‖ := by
  let W := test H b 0
  have hw : star W = W := test_self h.self b 0
  have hn : F (W x) = 0 := h.invariant 0 hx
  have hp : ray W (x + W x) ≤ ‖x + W x‖^2 := by
    have hv := h.gap (x + W x) (by rw [map_add, hx, hn, add_zero])
    rw [show W = test H b 0 from rfl, test_zero]
    linarith only [hv]
  have hm : -‖x - W x‖^2 ≤ ray W (x - W x) := by
    have hl (y : E) : -‖y‖^2 ≤ ray W y := by
      change -‖y‖^2 ≤ ray (test H b 0) y
      rw [test_zero]
      linarith only [h.norm y, mul_nonneg hb (sq_nonneg ‖y‖), sq_nonneg ‖y‖]
    exact hl _
  simp only [ray_real, map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, norm_add_sq_real, norm_sub_sq_real, ← move hw x (W x),
    real_inner_self_eq_norm_sq] at hp hm
  change ‖W x‖ ≤ ‖x‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hp,hm]

public theorem Selects.contract (h : Selects u P H F b) (hb : 0 ≤ b) (j : ℕ)
    {x : E} (hx : F x = 0) : ‖test H b j x‖ ≤ ‖x‖ := by
  induction j generalizing x with
  | zero => exact h.base hb hx
  | succ j ih =>
    let W := test H b j
    have hw : star W = W := test_self h.self b j
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [test]
    change ‖(-(1 : EndE) + (2:ℝ) • (W * W)) x‖ ^ 2 ≤ _
    simp only [add_apply, neg_apply, one_apply_eq_self, smul_apply, mul_apply_eq_comp,
      norm_add_sq_real, norm_neg, inner_neg_left, real_inner_smul_right, ← move hw x (W x),
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hsq : ‖W (W x)‖^2 ≤ ‖W x‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (ih (h.invariant j hx)) 2
    linarith only [hsq]

public theorem Selects.eigen (h : Selects u P H F b) (j : ℕ) (x : E) :
    test H b j (F x) = growth b j • F x := by
  induction j with
  | zero =>
    rw [test, growth]
    simp [h.kill, add_smul, add_comm]
  | succ j ih =>
    rw [test, growth, add_apply, neg_apply, one_apply_eq_self, smul_apply, mul_apply_eq_comp, ih,
      ContinuousLinearMap.map_smul_of_tower, ih, smul_smul, smul_smul,
      sub_smul, one_smul, sq, sub_eq_add_neg, add_comm, mul_assoc]

end
end TruthMines.Results.JointParityBarrier
