/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Variation

/-!
# Nonpositive variations at every required distance

In the product of the classical right sequence and the scaled
composition sequence, constant terms must be treated separately.
All interior products use two factors close to one half.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}

namespace Root

variable (p : Root k n d t)
include p

private lemma product_estimate (hi : 2 ≤ i) (hij : i ≤ j) :
    classicalRight k t i * v k t (j-i) ≤ d * (1/2+k*d)^2 +
      (if i = k+1 then d else 0) + (if i = j then d else 0) := by
  have hd := p.pos
  have hl : 0 ≤ (1/2:ℝ)+k*d := by positivity
  have hu : (1/2:ℝ)+k*d ≤ 1 := by linarith [p.kd]
  have hv (r : ℕ) : 0 ≤ v k t r ∧ v k t r ≤ 1 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · have h' := p.basic_bounds h
      constructor <;> linarith
  have hc : 0 ≤ (if i=k+1 then d else 0) := by split <;> linarith
  have hc' : 0 ≤ (if i=j then d else 0) := by split <;> linarith
  rcases le_or_gt i k with hik | hik
  · rw [right_short hi hik t, zero_mul]
    positivity
  rw [p.right_late hik, mul_assoc]
  have hh : v k t (i-k-1) * v k t (j-i) ≤ 1 :=
    (mul_le_of_le_one_left (hv _).1 (hv _).2).trans (hv _).2
  have he := mul_le_of_le_one_right hd.le hh
  by_cases h : i=k+1
  · rw [ite_eq_left h]
    linarith [mul_nonneg hd.le (sq_nonneg ((1:ℝ)/2+k*d))]
  by_cases h' : i=j
  · rw [ite_eq_left h']
    linarith [mul_nonneg hd.le (sq_nonneg ((1:ℝ)/2+k*d))]
  rw [ite_eq_right h, ite_eq_right h', add_zero, add_zero, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (p.basic_bounds (by omega : 1 ≤ i-k-1)).2
    (p.basic_bounds (by omega : 1 ≤ j-i)).2 (hv _).1 hl) hd.le

private lemma total_estimate :
    t*(1/2+k*d) + n*d*(1/2+k*d)^2 + 2*d ≤ 1/2 := by
  have hd := p.pos
  have hx : 0 ≤ k*d := by positivity
  have hy : k*d ≤ 1/2 := by linarith [p.kd]
  have hh : ((1:ℝ)/2+k*d)^2 ≤ 1/4 + 2*k*d := by nlinarith
  have hl : 1/4 ≤ ((1:ℝ)/2+k*d)^2 := by nlinarith
  have ht : t*(1/2+k*d) ≤ 1/4 + k*d + d := by nlinarith [p.eq, p.t_hi]
  linarith only [mul_le_mul_of_nonneg_right p.nd_hi (sq_nonneg ((1:ℝ)/2+k*d)),
    mul_le_mul_of_nonneg_right hl hx,hh,ht,hd,mul_le_mul_of_nonneg_right p.toScale.k_big hd.le]

lemma sign (hj : j ≤ n-k-1) : variation k t j ≤ 0 := by
  have hk : 1 ≤ k := by have := p.large; omega
  by_cases hz : j = 0
  · simp [hz, variation, solve]
  by_cases h1 : j = 1
  · rw [h1, variation, solve, applySeq, Icc_self, sum_singleton, right_zero,
      right_one hk, Nat.sub_self, v_zero, v_early t le_rfl hk, pow_one]
    linarith
  rw [variation, solve, right_zero, applySeq, sum_start _ (by omega : 1 ≤ j), right_one hk]
  have hd := p.pos
  let u := d*(1/2+k*d)^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hb : ∑ i ∈ Icc 2 j, classicalRight k t i * v k t (j-i) ≤ n*u+2*d := by
    have hh := sum_le_sum (s := Icc 2 j)
      (fun i hi => p.product_estimate (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq',sum_ite_eq'] at hh
    have hcard : ((Icc 2 j).card:ℝ) ≤ n := by
      exact_mod_cast (show (Icc 2 j).card ≤ n by rw [Nat.card_Icc]; omega)
    refine hh.trans ?_
    have hf := mul_le_mul_of_nonneg_right hcard hu
    unfold u at *
    split_ifs <;> linarith
  unfold u at hb
  linarith only [hb,p.total_estimate,(p.basic_bounds (by omega : 1 ≤ j)).1,
    mul_le_mul_of_nonneg_left (p.basic_bounds (by omega : 1 ≤ j-1)).2 p.t_pos.le]

end Root

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
