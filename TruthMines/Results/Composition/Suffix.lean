module

public import TruthMines.Results.Composition.Price
public import TruthMines.Results.Composition.Series

/-!
# A uniform upper bound for the suffix partition at s = q
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {q : ℕ}

def tilt := log (9/7:ℝ)
theorem tilt_pos : 0 < tilt := log_pos (by norm_num)

def bell (x : ℝ) := exp (-tilt * x^2)

theorem bell_nat (j : ℕ) : bell j = theta j := by
  have he : exp (-tilt) = 7/9 := by rw [exp_neg,tilt,exp_log (by norm_num)]; norm_num
  rw [bell,mul_comm,← Nat.cast_pow,exp_nat_mul,he,theta]

theorem bell_sum (q : ℕ) :
    ∑ i ∈ range (2*q+1), bell ((i:ℝ)-q) = 2*(∑ i ∈ range (q+1), theta i)-1 := by
  induction q with
  | zero => norm_num [bell,theta]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1+1)+1 by omega,sum_range_succ,sum_range_succ',
      sum_range_succ theta (k+1)]
    have he (i : ℕ) : ((i+1:ℕ):ℝ)-↑(k+1) = i-(k:ℝ) := by push_cast; ring
    simp_rw [he]
    rw [ih,show ((2*k+1:ℕ):ℝ)-↑k = ↑(k+1:ℕ) by push_cast; ring,
      Nat.cast_zero,zero_sub,show bell (-↑(k+1:ℕ)) = bell (k+1:ℕ) by simp only [bell,neg_sq],bell_nat]
    ring

theorem scalar_sum (hq : 2 ≤ q) :
    (9/7:ℝ)^2 * (∑ i : Grid q, bell ((i.val:ℝ)-q)) ≤ 5851/1000 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ bell ((i:ℝ)-q)) (2*q+1),bell_sum]
  exact theta_bound _ (by omega)

theorem price_relax (z : Fin q → Grid q) :
    price tilt z ≤ ∏ i, ((9/7:ℝ)^2 * bell (displacement z i)) := by
  unfold price
  split
  · have hh : exp (2*tilt) = (9/7:ℝ)^2 := by rw [two_mul,exp_add,tilt,exp_log (by norm_num),sq]
    simp_rw [← hh,bell,← exp_add]
    rw [← Real.exp_sum,sum_add_distrib,← mul_sum (a := -tilt),sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,exp_le_exp]
    have he : variance q q ≤ 2*q := mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (by positivity))
    unfold normSq
    linarith [mul_le_mul_of_nonneg_left he tilt_pos.le]
  · exact prod_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le)

theorem suffix_cost (hq : 2 ≤ q) : log (partition q q tilt) ≤ 1.767*q := by
  have he := sum_le_sum (s := univ) (fun (z : Fin q → Grid q) _ ↦ price_relax z)
  unfold displacement at he
  rw [← Fintype.prod_sum (fun _ : Fin q ↦ fun i : Grid q ↦
    (9/7:ℝ)^2 * bell ((i.val:ℝ)-q)),prod_const,card_univ,Fintype.card_fin,← mul_sum] at he
  have hh := he.trans (pow_le_pow_left₀
    (mul_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ ↦ (exp_pos _).le))) (scalar_sum hq) q)
  have hl := log_le_log (zero_lt_one.trans (partition_gt hq hq tilt_pos)) hh
  rw [log_pow] at hl
  linarith [mul_le_mul_of_nonneg_left lnTheta_upper (Nat.cast_nonneg (α := ℝ) q)]

end TruthMines.Results.Composition
