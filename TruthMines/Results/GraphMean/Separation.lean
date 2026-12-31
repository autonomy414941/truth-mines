module

public import TruthMines.Results.GraphMean.SecondArc
public import TruthMines.Results.GraphMean.Spectrum
public import TruthMines.Results.GraphMean.Channel

/-!
# Separation of the mean vectors of arbitrary ordered graphs
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

lemma transform_bound (hA : 0 ≤ A) (hz : ‖z‖ ≤ exp A) (hv : ‖v‖ ≤ exp A)
    (p : Parameter) (G F : Graph n) :
    ‖transform p G z v 1 - transform p F z v 1‖ ≤
      distance n (mean p G) (mean p F) * exp (2*n*A) := by
  simp only [transform_poly,← sum_sub_distrib,distance,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← sub_mul,← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,norm_pow,norm_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz i)
    (pow_le_pow_left₀ (norm_nonneg _) hv j) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp,← add_mul]
  exact mul_le_mul_of_nonneg_right (by
    linarith [(Nat.cast_lt (α := ℝ)).mpr (mem_range.mp hi),
      (Nat.cast_lt (α := ℝ)).mpr (mem_range.mp hj)]) hA

def exponent (p : Parameter) := 4*10^8 + 3201/(rate p)^2

lemma exponent_pos (p : Parameter) : 0 < exponent p := by
  have := rate_pos p
  unfold exponent
  positivity

lemma cost_undo (p : Parameter) (h : Window n s) :
    2*n*((5/(s:ℝ))^2/(rate p)^2) ≤ 3200/(rate p)^2*(s:ℝ)^2 := by
  have hs := h.pos
  have hp := rate_pos p
  calc
    _ ≤ 2*(64*(s:ℝ)^4)*((5/(s:ℝ))^2/(rate p)^2) := by gcongr; exact h.upper_real
    _ = _ := by field_simp; ring

lemma separation (h : Window n s) (hne : G ≠ F) (p : Parameter) :
    exp (-(exponent p * √(n:ℝ))) ≤ distance n (mean p G) (mean p F) := by
  obtain ⟨z,v,hz,hv,hz',hv',hu⟩ := two_arcs h hne
  have hs := h.pos
  have hp := rate_pos p
  have hc := transform_bound (by positivity) (inverse_bound p hz hz') (inverse_bound p hv hv') p G F
  rw [transfer,transfer,channel_inverse,channel_inverse,channel_one,← mul_sub,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hc
  have hh : exp (-(1/(rate p)^2)) ≤ (rate p)^2 := by
    rw [exp_neg,← one_div,div_le_iff₀ (by positivity)]
    have hh := add_one_le_exp (1/(rate p)^2)
    have he := mul_le_mul_of_nonneg_left hh (sq_nonneg (rate p))
    rw [mul_add,mul_one,mul_one_div,div_self (by positivity)] at he
    linarith [sq_nonneg (rate p)]
  have he := (mul_le_mul hh hu (exp_pos _).le (by positivity)).trans hc
  rw [← exp_add,← div_le_iff₀ (exp_pos _),← exp_sub] at he
  refine le_trans (exp_le_exp.mpr ?_) he
  have ha := mul_le_mul_of_nonneg_left h.sqrt_bounds.1 (exponent_pos p).le
  have hb := mul_le_mul_of_nonneg_left (h.one.trans h.sq)
    (by positivity : 0 ≤ 1/(rate p)^2)
  unfold exponent at *
  rw [show 3201/(rate p)^2 = 3200/(rate p)^2+1/(rate p)^2 by ring] at ha ⊢
  linarith [cost_undo p h]

end

end TruthMines.Results.GraphMean
