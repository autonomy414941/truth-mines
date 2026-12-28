/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Mass

/-!
# Comparing scales using the first moment

Bernoulli inequalities in both directions compare the total after
rescaling with the density, retaining a sum of all earlier deficits.
This term will determine the first correction away from the boundary.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

lemma linear_sum {P Q : ℕ → ℝ} (hz : P 0 = 0) (hz' : Q 0 = 0)
    (hs : ∀ i, (1+i*d)*(P (i+1)-P i) ≤ Q (i+1)-Q i) (a : ℕ) :
    (1+a*d)*P a - d*(∑ i ∈ Icc 1 a, P i) ≤ Q a := by
  induction a with
  | zero => simp [hz,hz']
  | succ a ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith only [ih,hs a]

lemma density_mono (F : FeasibleProfile q (k+1)) (h : a ≤ b) :
    density F a ≤ density F b :=
  mass_mono (scaled_nonneg _ (by positivity)) (scaled_nonneg _ (by positivity)) h

lemma scale_up (F : FeasibleProfile q (k+1)) (hq : 2 ≤ q) (hd : 0 ≤ d)
    (he : q*t = 1+d) (ha : b ≤ a) :
    (1+d)^(k+1) * ((1+b*d)*density F a - d*(∑ i ∈ Icc 1 b, density F i)) ≤
      mass k a (scaled F.l t) (scaled F.r t) := by
  let Q := fun i => mass k i (scaled F.l t) (scaled F.r t)
  let P := fun i => (1+d)^(k+1)*density F i
  have hs (i : ℕ) : (1+i*d)*(P (i+1)-P i) ≤ Q (i+1)-Q i := by
    unfold P Q
    rw [← mul_sub,scaled_increment F i he.symm hq,show k+(i+1) = i+(k+1) by omega,
      pow_add (1+d) i (k+1),mul_assoc ((1+d)^i)]
    exact mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith : -2 ≤ d) i)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (density_mono F (Nat.le_succ i))))
  have hfull := linear_sum (P := P) (Q := Q) (by simp [P,density]) (by simp [Q]) hs a
  have hh : ∑ i ∈ Icc 1 b, (P a-P i) ≤ ∑ i ∈ Icc 1 a, (P a-P i) := by
    refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right ha) fun i hi _ => sub_nonneg.mpr ?_
    exact mul_le_mul_of_nonneg_left (density_mono F (mem_Icc.mp hi).2) (by positivity)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel] at hh
  have ht : (1+b*d)*P a - d*(∑ i ∈ Icc 1 b, P i) ≤ Q a := by
    linarith only [hfull,mul_le_mul_of_nonneg_left hh hd]
  unfold P Q at ht
  rw [← mul_sum] at ht
  linarith only [ht]

lemma scale_simple (F : FeasibleProfile q (k+1)) (hq : 2 ≤ q) (hd : 0 ≤ d)
    (he : q*t = 1+d) (a : ℕ) :
    (1+d)^(k+1)*density F a ≤ mass k a (scaled F.l t) (scaled F.r t) := by
  simpa using scale_up F hq hd he (Nat.zero_le a)

private lemma inverse_bernoulli (hd : 0 ≤ d) (i : ℕ) :
    (1+i*(-d))*(1+d)^i ≤ 1 := by
  have hs : -2 ≤ 1/(1+d) - 1 := by linarith [show 0 ≤ 1/(1+d) by positivity]
  have ht : -d ≤ 1/(1+d) - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg d]
  have h := one_add_mul_le_pow hs i
  rw [add_sub_cancel,div_pow,one_pow,le_div_iff₀ (by positivity)] at h
  exact le_trans (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) _) (by positivity)) h

lemma scale_down (F : FeasibleProfile q (k+1)) (hq : 2 ≤ q) (hd : 0 ≤ d)
    (he : q*t = 1+d) (a : ℕ) :
    let Q := fun i => mass k i (scaled F.l t) (scaled F.r t)
    (1-a*d)*Q a + d*(∑ i ∈ Icc 1 a, Q i) ≤ (1+d)^(k+1)*density F a := by
  intro Q
  let P := fun i => (1+d)^(k+1)*density F i
  have hs (i : ℕ) : (1+i*(-d))*(Q (i+1)-Q i) ≤ P (i+1)-P i := by
    unfold P Q
    rw [← mul_sub,scaled_increment F i he.symm hq,show k+(i+1) = i+(k+1) by omega,pow_add,
      mul_assoc,← mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity)
      (sub_nonneg.mpr (density_mono F (by omega)))) (inverse_bernoulli hd i)
  have ht := linear_sum (P := Q) (Q := P) (by simp [Q]) (by simp [P,density]) hs a
  unfold P at ht
  linarith only [ht]

end

end TruthMines.NonOverlappingCodes.OverlapTransition
