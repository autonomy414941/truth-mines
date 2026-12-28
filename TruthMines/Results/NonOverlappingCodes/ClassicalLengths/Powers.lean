/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Cut

/-!
# Lengths just below powers of two

We work with odd n satisfying n + 1000 k + 1 = 2^(k+1).
The starting run length and the numerical margins throughout are
chosen to simplify uniform estimates.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}

/-- Parameters of the infinite family. -/
structure Length (k n : ℕ) : Prop where
  large : 10^9 ≤ k
  eq : n + 1000*k + 1 = 2^(k+1)

private lemma power_surplus (hk : 1024 ≤ k) :
    10^150*(k+1)^6 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show 1024 = 128*8 by decide, pow_mul]
    norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have hh := Nat.pow_le_pow_left (show 10*(k+1+1) ≤ 11*(k+1) by omega) 6
    rw [mul_pow, mul_pow] at hh
    linarith [Nat.zero_le (2^k)]

namespace Length

lemma family (hk : 10^9 ≤ k) : Length k (2^(k+1) - 1000*k - 1) := by
  have hh := power_surplus (k := k) (by omega)
  have he : k+1 ≤ (k+1)^6 := Nat.le_self_pow (by decide) _
  refine ⟨hk,?_⟩
  rw [pow_succ 2 k]
  omega

variable (l : Length k n)
include l

lemma huge : 10^150*(k+1)^6 ≤ n := by
  have hh := power_surplus (k := k) (by have := l.large; omega)
  have he := l.eq
  rw [pow_succ] at he
  have hk : k+1 ≤ (k+1)^6 := Nat.le_self_pow (by decide) _
  omega

lemma room : 10^140*(k+1) ≤ n := by
  have := l.huge
  have hk : k+1 ≤ (k+1)^6 := Nat.le_self_pow (by decide) _
  omega

lemma odd : n/2 + n/2 + 1 = n := by
  have he := l.eq
  rw [pow_succ] at he
  omega

lemma real_eq : (n:ℝ) + 1000*k + 1 = 2^(k+1) := by exact_mod_cast l.eq

lemma k_big : (10:ℝ)^9 ≤ k := by exact_mod_cast l.large

lemma tiny (hd : 0 ≤ d) (hu : n*d ≤ 100) : ((k:ℝ)+1)^3*d ≤ 1/10^140 := by
  have hk : (10:ℝ)^150*((k:ℝ)+1)^6 ≤ n := by exact_mod_cast l.huge
  have h : ((k:ℝ)+1)^3 ≤ ((k:ℝ)+1)^6 := pow_le_pow_right₀ (by simp) (by decide)
  linarith only [hu, mul_le_mul_of_nonneg_right hk hd, mul_le_mul_of_nonneg_right h hd]

lemma tiny_two (hd : 0 ≤ d) (hu : n*d ≤ 100) : ((k:ℝ)+1)^2*d ≤ 1/10^140 := by
  refine le_trans ?_ (l.tiny hd hu)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (by decide)) hd

end Length

/-- A common scale for estimates at the classical root and at the
root of the prefix of a competing partition. -/
structure Scale (k : ℕ) (d t : ℝ) : Prop where
  large : 10^9 ≤ k
  pos : 0 < d
  eq : 2*t = 1+d
  small : ((k:ℝ)+1)^2*d ≤ 1/10^140

namespace Scale

variable (s : Scale k d t)
include s

lemma k_big : (10:ℝ)^9 ≤ k := by exact_mod_cast s.large

lemma kd : ((k:ℝ)+1)*d ≤ 1/10^140 := by
  refine le_trans ?_ s.small
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) (by decide)) s.pos.le

lemma tiny : d ≤ 1/10^140 := by nlinarith [s.kd, s.pos, Nat.cast_nonneg (α := ℝ) k]

lemma t_lo : 1/2 ≤ t := by linarith [s.eq, s.pos]
lemma t_pos : 0 < t := by linarith [s.t_lo]
lemma t_hi : t ≤ 51/100 := by linarith [s.tiny, s.eq]

lemma power_bound (hi : i ≤ k+1) :
    (1+d)^i ≤ 1 + (i:ℝ)*d + d/10^100 := by
  have h := s.pos
  have hi' : (i:ℝ) ≤ k+1 := by exact_mod_cast hi
  have hs : (i:ℝ)*d ≤ 1/10^140 :=
    (mul_le_mul_of_nonneg_right hi' h.le).trans s.kd
  have hh := one_add_mul_le_pow (show -2 ≤ -d by linarith [s.tiny]) i
  have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤ (1+d)^i by positivity)
  rw [← mul_pow] at ht
  have hv : ((1 + -d)*(1+d))^i ≤ 1 := pow_le_one₀
    (mul_nonneg (by linarith [s.tiny]) (by positivity)) (by nlinarith [sq_nonneg d])
  have hs2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi' 2) h.le
  apply le_of_mul_le_mul_left _ (show 0 < 1-(i:ℝ)*d by linarith)
  linarith only [ht,hv,mul_le_mul_of_nonneg_right (hs2.trans s.small) h.le,
    mul_le_mul_of_nonneg_right hs h.le,h]

lemma power_two (hi : i ≤ k+1) : (1+d)^i ≤ 2 := by
  have hi' : (i:ℝ) ≤ k+1 := by exact_mod_cast hi
  linarith [s.power_bound hi, mul_le_mul_of_nonneg_right hi' s.pos.le, s.kd, s.tiny]

lemma geom (hi : i ≤ k+1) : (2:ℝ)^i * t^i ≤ 2 := by
  rw [← mul_pow, s.eq]
  exact s.power_two hi

end Scale

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
