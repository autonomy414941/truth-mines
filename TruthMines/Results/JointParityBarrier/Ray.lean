module
public import TruthMines.Results.JointParityBarrier.Statement.Tests
public import TruthMines.Results.JointParityBarrier.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Quadratic-form identities for the shifted doubling polynomial. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E
attribute [local instance] InnerProductSpace.complexToReal


omit [CompleteSpace E] in
public theorem ray_real (A : EndE) (x : E) : ray A x = ⟪x, A x⟫_ℝ := by
  rw [ray, real_inner_eq_re_inner ℂ]
  rfl

public theorem move {A : EndE} (h : star A = A) (x y : E) :
    ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, ← h, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, h]

public theorem quadratic_contraction {A : EndE} (h : star A = A)
    (hlo : ∀ v, -‖v‖^2 ≤ ray A v) (hhi : ∀ v, ray A v ≤ ‖v‖^2) (x : E) :
    ‖A x‖ ≤ ‖x‖ := by
  have hp := hhi (x + A x)
  have hm := hlo (x - A x)
  simp only [ray_real, map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, norm_add_sq_real, norm_sub_sq_real, ← move h x (A x),
    real_inner_self_eq_norm_sq] at hp hm
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hp, hm]

public theorem test_self {A : EndE} (h : star A = A) (b : ℝ) (j : ℕ) :
    star (test A b j) = test A b j := by
  induction j with
  | zero => simp only [test, star_add, star_smul, star_sub, star_one, star_trivial, h]
  | succ j ih => simp only [test, star_add, star_neg, star_one, star_smul, star_mul, star_trivial, ih]

omit [CompleteSpace E] in
public theorem test_comm {A P : EndE} (h : Commute P A) (b : ℝ) (j : ℕ) :
    Commute P (test A b j) := by
  induction j with
  | zero =>
    rw [test]
    exact ((Commute.one_right P).smul_right b).add_right ((Commute.one_right P).sub_right h)
  | succ j ih =>
    rw [test]
    exact (Commute.one_right P).neg_right.add_right ((ih.mul_right ih).smul_right (2:ℝ))

omit [CompleteSpace E] in
public theorem test_zero (A : EndE) (b : ℝ) (x : E) :
    ray (test A b 0) x = ‖x‖^2 + (b * ‖x‖^2 - ray A x) := by
  simp only [test, ray_real, add_apply, sub_apply, smul_apply, one_apply_eq_self, inner_add_right,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

public theorem test_tangent {A : EndE} (h : star A = A) (b : ℝ) (j : ℕ) (x : E) :
    ‖x‖^2 + 4^j * (b * ‖x‖^2 - ray A x) ≤ ray (test A b j) x := by
  induction j with
  | zero => simp only [test_zero, pow_zero, one_mul, le_refl]
  | succ j ih =>
    have hr := sq_nonneg ‖x - test A b j x‖
    rw [norm_sub_sq_real] at hr
    rw [test, pow_succ (4:ℝ) j]
    simp only [ray_real, add_apply, neg_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      inner_add_right, inner_neg_right, real_inner_smul_right, ← move (test_self h b j) x (test A b j x),
      real_inner_self_eq_norm_sq] at ih ⊢
    linarith only [hr, ih]

public theorem test_contract {A : EndE} (h : star A = A)
    {b : ℝ} (hb : 0 ≤ b) (hlo : ∀ x, b * ‖x‖^2 ≤ ray A x)
    (hhi : ∀ x, ray A x ≤ ‖x‖^2) (j : ℕ) (x : E) : ‖test A b j x‖ ≤ ‖x‖ := by
  induction j generalizing x with
  | zero =>
    refine quadratic_contraction (test_self h b 0) (fun v => ?_) (fun v => ?_) x
    · rw [test_zero]
      linarith only [hhi v, mul_nonneg hb (sq_nonneg ‖v‖), sq_nonneg ‖v‖]
    · rw [test_zero]
      linarith only [hlo v]
  | succ j ih =>
    let W := test A b j
    have hw : star W = W := test_self h b j
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [test]
    change ‖(-(1 : EndE) + (2:ℝ) • (W * W)) x‖ ^ 2 ≤ _
    simp only [add_apply, neg_apply, one_apply_eq_self, smul_apply, mul_apply_eq_comp,
      norm_add_sq_real, norm_neg, inner_neg_left, real_inner_smul_right, ← move hw x (W x),
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hsq : ‖W (W x)‖^2 ≤ ‖W x‖^2 := pow_le_pow_left₀ (norm_nonneg _) (ih (W x)) 2
    linarith only [hsq]

end
end TruthMines.Results.JointParityBarrier
