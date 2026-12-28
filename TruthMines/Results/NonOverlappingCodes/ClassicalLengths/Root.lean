/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Powers

/-!
# The classical root

The root equation in d is 2^(k+1) d = (1+d)^(k+1).
At the small solution the scaled initial k coefficients sum to one.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}

lemma geom_sum (t : ℝ) (k : ℕ) :
    (1-t) * (∑ i ∈ Icc 1 k, t^i) = t - t^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih, pow_succ t (k+1)]
    ring

/-- Root of the classical left polynomial in alphabet units. -/
structure Root (k n : ℕ) (d t : ℝ) : Prop extends Scale k d t where
  length : Length k n
  root : t^(k+1) = d

lemma Length.get_root (l : Length k n) : ∃ d t, Root k n d t := by
  let N := (2:ℝ)^(k+1)
  let b := 2/N
  have hn : 0 < N := by unfold N; positivity
  have hb : 0 < b := by unfold b; positivity
  have hnb : N*b = 2 := by unfold b; field_simp
  have hu : (n:ℝ)*b ≤ 100 := by
    have hh : (n:ℝ) ≤ N := by unfold N; linarith [l.real_eq, l.k_big]
    linarith [mul_le_mul_of_nonneg_right hh hb.le]
  let g (x : ℝ) := N*x - (1+x)^(k+1)
  have hc : Continuous g := by unfold g; fun_prop
  have hs : Scale k b ((1+b)/2) := ⟨l.large,hb,by ring,l.tiny_two hb.le hu⟩
  have hg : 0 ≤ g b := sub_nonneg.mpr ((hs.power_two le_rfl).trans hnb.ge)
  obtain ⟨d,hde,hd⟩ := intermediate_value_Icc hb.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g 0) (g b) from ⟨by simp [g],hg⟩)
  have hd' : 0 < d := lt_of_le_of_ne hde.1 (by rintro rfl; simp [g] at hd)
  let t := (1+d)/2
  have hd1 : n*d ≤ 100 := (mul_le_mul_of_nonneg_left hde.2 (by positivity)).trans hu
  have s : Scale k d t := ⟨l.large,hd',by unfold t; ring,l.tiny_two hd'.le hd1⟩
  refine ⟨d,t,s,l,?_⟩
  apply mul_left_cancel₀ hn.ne'
  unfold g at hd
  rw [show N = 2^(k+1) from rfl, ← mul_pow, s.eq]
  exact (sub_eq_zero.mp hd).symm

namespace Root
variable (p : Root k n d t)
include p

lemma sum : ∑ i ∈ Icc 1 k, t^i = 1 := by
  have hh := geom_sum t k
  rw [p.root] at hh
  apply mul_left_cancel₀ (by linarith [p.t_hi] : 1-t ≠ 0)
  linarith [p.eq]

lemma relation : ((n:ℝ) + 1000*k + 1)*d = (1+d)^(k+1) := by
  rw [p.length.real_eq, ← p.eq, mul_pow, p.root]

lemma nd_lo : 1 - (1000*(k:ℝ)+1)*d ≤ n*d := by
  linarith only [p.relation, one_le_pow₀ (by linarith [p.pos] : 1 ≤ 1+d) (n := k+1)]

lemma nd_hi : (n:ℝ)*d ≤ 1 - 990*k*d := by
  have hh := p.power_bound (i := k+1) le_rfl
  push_cast at hh
  linarith only [hh,p.relation,p.pos,
    mul_le_mul_of_nonneg_right p.toScale.k_big p.pos.le]

lemma near : 99/100 ≤ (n:ℝ)*d ∧ (n:ℝ)*d ≤ 1 := by
  constructor
  · linarith [p.nd_lo, p.kd, p.pos]
  · linarith only [p.nd_hi, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p.pos.le]

end Root

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
