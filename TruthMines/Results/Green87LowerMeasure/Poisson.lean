module

public import TruthMines.Results.Green87LowerMeasure.Process

/-! Affine functions of the height under the killed Poisson transition. -/
@[expose] public section

noncomputable section
namespace TruthMines.Results.Green87LowerMeasure
open Finset Real

private lemma first_moment (d : ℕ) :
    ∑ j ∈ range (d+2), (j:ℝ) / j.factorial =
      ∑ j ∈ range (d+1), (1:ℝ) / j.factorial := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_div, add_zero]
  apply sum_congr rfl
  intro j _
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

private lemma linear_sum (d : ℕ) (v s : ℝ) :
    ∑ j ∈ range (d+2), (v + (1 - (j:ℝ)) * s) / j.factorial =
      v * (∑ j ∈ range (d+2), (1:ℝ)/j.factorial) + s / (d+1).factorial := by
  simp_rw [show ∀ j : ℕ, (v + (1 - (j:ℝ)) * s) / j.factorial =
    (v+s) * (1/j.factorial) - s * (j/j.factorial) from fun j => by ring]
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, first_moment, sum_range_succ]
  ring

lemma linear_lower (t : ℕ) {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s)
    (ht : v ≤ t*s) :
    exp 1 * v ≤ ∑ j ∈ range (t+2), (v + (1 - (j:ℝ)) * s) / j.factorial := by
  rw [linear_sum, mul_comm (exp 1)]
  have he := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := t+2) (by omega)
  simp only [one_pow, one_mul] at he
  refine (mul_le_mul_of_nonneg_left he hv).trans ?_
  rw [mul_add]
  apply add_le_add_right
  refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity)) ?_
  rw [Nat.factorial_succ (t+1), Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hs]

private lemma linear_upper (d : ℕ) :
    ∑ j ∈ range (d+2), ((↑(d+1-j) : ℝ) + 2) / j.factorial ≤ (d+2:ℝ)*exp 1 := by
  have he := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (d+2+1)
  simp only [one_pow] at he
  rw [sum_range_succ] at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (d:ℝ)+2))
  calc
    _ = ∑ j ∈ range (d+2), ((d+2:ℝ) + (1-j)*1) / j.factorial := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.cast_sub (by have := mem_range.mp hj; omega), Nat.cast_succ]
      ring
    _ = _ := by
      rw [linear_sum, mul_add, Nat.factorial_succ (d+1), Nat.cast_mul, Nat.cast_succ, Nat.cast_succ]
      congr 1
      field_simp; ring

private lemma renew_step (d : ℕ) :
    renew (d+1) = exp 1 * renew d -
      ∑ j ∈ range (d+1), renew (d-j) / (j+1).factorial := by
  rw [renew]

private lemma renew_ratio (d : ℕ) :
    ∀ j ≤ d, renew j / (j+2:ℝ) ≤ renew d / (d+2:ℝ) := by
  induction d with
  | zero => intro j hj; obtain rfl := Nat.eq_zero_of_le_zero hj; exact le_rfl
  | succ d ih =>
    let r := renew d / (d+2:ℝ)
    have hr : 0 ≤ r := by
      have hh := ih 0 (Nat.zero_le _)
      rw [renew] at hh
      exact le_trans (by positivity) hh
    have hu := linear_upper d
    rw [sum_range_succ', Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_zero,
      Nat.cast_succ] at hu
    simp only [Nat.add_sub_add_right] at hu
    have hsum : (∑ j ∈ range (d+1), renew (d-j) / (j+1).factorial) ≤
        r * ∑ j ∈ range (d+1), ((↑(d-j) : ℝ)+2) / (j+1).factorial := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro j _
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mp (ih _ (Nat.sub_le d j))) (by positivity)
    have hnext : r ≤ renew (d+1) / (↑(d+1)+2:ℝ) := by
      rw [le_div_iff₀ (by positivity), renew_step, Nat.cast_succ]
      have hd : r * (d+2:ℝ) = renew d := div_mul_cancel₀ _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hu hr, hsum, congrArg (exp 1 * ·) hd]
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|hlt
    · exact le_rfl
    · exact (ih j (by omega)).trans hnext

lemma renew_lower (d : ℕ) : (d+2:ℝ)/2 ≤ renew d := by
  have h := renew_ratio d 0 (Nat.zero_le _)
  rw [renew, le_div_iff₀ (by positivity), Nat.cast_zero] at h
  linarith

end TruthMines.Results.Green87LowerMeasure
