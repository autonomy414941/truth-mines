module

public import TruthMines.Results.Switching.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Combine the real and binary bounds directly on arbitrary codes.
The squared norm of the sum of tensor vectors is a sum of products
of the costs. Its coordinate in the handle direction already gives
the square of the code size. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Real
namespace TruthMines.Results.Switching

variable {I : Type} [Fintype I] {n l : ℕ} {f : Guess n}

theorem real_bound {w : I → Fin l → Pair n} (h : Code (product f) w) :
    (Fintype.card I : ℝ)^2 ≤ ∑ a, ∏ i, cost (w a i) := by
  let t (a : I) := tensor (fun i => realVec (w a i))
  have norm (a : I) : t a ⬝ᵥ t a = ∏ i, cost (w a i) := by
    unfold t
    rw [tensor_dot]
    simp_rw [real_self]
  have orth (a b : I) (ne : a ≠ b) : t a ⬝ᵥ t b = 0 := by
    obtain ⟨i,e⟩ := h a b ne
    unfold t
    rw [tensor_dot]
    exact prod_eq_zero (mem_univ i) (real_edge _ e)
  let s := ∑ a, t a
  have handle : s (fun _ => none) = Fintype.card I := by
    simp [s, Finset.sum_apply,t,tensor, real_none]
  have lower : (Fintype.card I : ℝ)^2 ≤ s ⬝ᵥ s := by
    rw [← handle, sq, dotProduct]
    exact single_le_sum (f := fun z => s z * s z) (fun z _ => mul_self_nonneg _)
      (mem_univ _)
  apply lower.trans_eq
  unfold s
  rw [sum_dotProduct]
  refine sum_congr rfl fun a _ => ?_
  rw [dotProduct_sum,sum_eq_single a]
  · exact norm a
  · exact fun b _ ne => orth _ _ ne.symm
  simp

def ratio (n : ℕ) : ℝ := 36 / (6 * (total n : ℝ) + 1)

theorem ratio_pos (n : ℕ) : 0 < ratio n := by unfold ratio; positivity

theorem at_most (hn : 0 < n) (x : Pair n) :
    cost x ≤ ratio n * ↑(∑ z, weight z * count z x) := by
  have pos : 1 ≤ (total n : ℝ) := by exact_mod_cast total_pos hn
  rcases x with ⟨v|v,t⟩
  · have g : (total n : ℝ) + 1 ≤ ↑(∑ z, weight z * demand z v) := by
      exact_mod_cast Nat.succ_le_of_lt (gain v)
    change 6 ≤ ratio n * ↑(∑ z, weight z * demand z v)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g (ratio_pos n).le)
    unfold ratio
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  change 5 ≤ ratio n * ↑(∑ z : Site n, weight z * 1)
  simp_rw [mul_one]
  change 5 ≤ ratio n * total n
  unfold ratio
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

def ceiling (n : ℕ) := √(ratio n * (6 * (total n : ℝ)))

theorem ceiling_nonneg (n : ℕ) : 0 ≤ ceiling n := sqrt_nonneg _

theorem ceiling_lt (n : ℕ) : ceiling n < 6 := by
  unfold ceiling ratio
  rw [sqrt_lt' (by norm_num), div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

theorem product_bound (hn : 0 < n) {w : I → Fin l → Pair n} (h : Code (product f) w) :
    (Fintype.card I : ℝ) ≤ ceiling n ^ l := by
  let d (a : I) (i : Fin l) := ∑ z, weight z * count z (w a i)
  have bin : (∑ a, ∏ i, (d a i : ℝ)) ≤ (6 * (total n : ℝ))^l := by
    exact_mod_cast weighted_rank h weight count (productFit f)
  have hp := ratio_pos n
  suffices (Fintype.card I : ℝ)^2 ≤ (ceiling n ^ l)^2 from
    le_of_sq_le_sq this (pow_nonneg (ceiling_nonneg _) _)
  refine (real_bound h).trans ?_
  calc
    _ ≤ ∑ a, ∏ i, ratio n * (d a i : ℝ) :=
      sum_le_sum fun a _ => prod_le_prod₀ (fun i _ => (cost_pos _).le) (fun i _ => at_most hn _)
    _ = ratio n ^ l * ∑ a, ∏ i, (d a i : ℝ) := by
      simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_sum]
    _ ≤ ratio n ^ l * (6 * (total n : ℝ))^l := mul_le_mul_of_nonneg_left bin (by positivity)
    _ = (ceiling n ^ l)^2 := by
      rw [← mul_pow,pow_right_comm,ceiling,sq_sqrt (by positivity)]

end TruthMines.Results.Switching
