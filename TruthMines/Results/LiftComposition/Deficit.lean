module

public import TruthMines.Results.LiftComposition.Condition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Paying for one independent replacement with an entropy difference. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {Ω Γ Δ X Y U T I J : Type} [Fintype Ω] [Fintype Γ] [Fintype Δ]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype T] [Fintype I] [Fintype J]

open Real

private theorem root_gap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    (√q - √p)^2 ≤ p * (-log q) - p * (-log p) + q - p := by
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    simp [Real.sq_sqrt hq]
  have k := hs h
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr k) (sqrt_pos.mpr h))) hp
  have e : p * (√q / √p) = √q * √p := by
    rw [mul_div_assoc', div_eq_iff (sqrt_pos.mpr h).ne',mul_assoc,Real.mul_self_sqrt hp,
      mul_comm]
  rw [Real.log_div (sqrt_pos.mpr k).ne' (sqrt_pos.mpr h).ne',Real.log_sqrt hq,Real.log_sqrt hp,
    mul_sub,mul_sub,e] at h₁
  rw [sub_sq,Real.sq_sqrt hq,Real.sq_sqrt hp]
  linarith

private theorem root_linear (p q d : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    d * (q-p) ≤ (√q - √p)^2 + d^2 / 2 * (p+q) := by
  have k : d * (q-p) = d * (√q - √p) * (√q + √p) := by
    rw [mul_assoc, mul_comm (√q - √p), ← sq_sub_sq, Real.sq_sqrt hq,Real.sq_sqrt hp]
  have h₀ := sq_nonneg ((√q - √p) - d / 2 * (√q + √p))
  have h₁ : (√q + √p)^2 ≤ 2 * (p+q) := by
    nlinarith [sq_nonneg (√q - √p), Real.sq_sqrt hp, Real.sq_sqrt hq]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg d)
  rw [k]
  linarith

private theorem move_atom (p q δ M f : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) (hf : |f| ≤ M) :
    δ * (q*f - p*f) ≤ p * (-log q) - p * (-log p) + q - p +
        (δ * M)^2 / 2 * (p+q) := by
  have hd : (δ*f)^2 ≤ (δ*M)^2 := by
    rw [mul_pow,mul_pow,← sq_abs f]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg f) hf _) (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd
    (show (0:ℝ) ≤ 2 by norm_num)) (add_nonneg hp hq)
  linarith [root_linear p q (δ*f) hp hq,root_gap hp hq hs]

theorem move_distribution (p q : Law U) (δ M : ℝ) (f : U → ℝ)
    (hs : ∀ a, 0 < p.w a → 0 < q.w a) (hf : ∀ a, |f a| ≤ M) :
    δ * (q.mean f - p.mean f) + p.entropy ≤
      p.mean (fun a => -log (q.w a)) + (δ*M)^2 := by
  have h := sum_le_sum (s := univ) fun a _ =>
    move_atom (p.w a) (q.w a) δ M (f a) (p.nonneg a) (q.nonneg a) (hs a) (hf a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum, p.total, q.total] at h
  unfold Law.entropy Law.mean
  linarith

end TruthMines.Results.LiftComposition
