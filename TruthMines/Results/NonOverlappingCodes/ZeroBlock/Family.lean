/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Plateau

/-!
# The cutoffs and the classical scale
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y : ℝ}
variable {D : ℕ → ℕ}

/-- The gap of z+5 below the power of two is used to sign a
linear term in the change of scale. -/
structure Family (z k : ℕ) (d t : ℝ) : Prop extends Scale z d t where
  big : 10^16 ≤ z
  cutoff : k+z+5 = 2^(z+1)
  root : t^(z+1) = d

lemma family (hz : 10^16 ≤ z) :
    ∃ d t, Family z (2^(z+1)-z-5) d t := by
  have h := Length.family (k := z) (by omega)
  obtain ⟨d,t,p⟩ := h.get_root
  refine ⟨d,t,p.toScale,hz,?_,p.root⟩
  have := h.eq
  omega

namespace Family
variable (p : Family z k d t)
include p

lemma z_big : (10:ℝ)^16 ≤ z := by exact_mod_cast p.big

lemma room : 10^20 * (z+1) ≤ k := by
  have h := Length.family (k := z) p.large
  have := h.room
  have := h.eq
  have := p.cutoff
  omega

lemma z_le : z ≤ k := by have := p.room; omega

lemma relation : ((k:ℝ)+z+5)*d = (1+d)^(z+1) := by
  rw [show (k:ℝ)+z+5=2^(z+1) by exact_mod_cast p.cutoff, ← p.eq,mul_pow,p.root]

lemma length_est : 1-4*d ≤ k*d ∧ (k:ℝ)*d ≤ 1-39/10*d := by
  have he := one_add_mul_le_pow (show -2 ≤ d by linarith [p.pos]) (z+1)
  have hu := p.power_bound (i := z+1) le_rfl
  push_cast at he hu
  constructor <;> linarith only [p.relation,he,hu,p.pos]

lemma close : 99/100 ≤ (k:ℝ)*d ∧ (k:ℝ)*d ≤ 1 := by
  constructor <;> linarith only [p.length_est,p.tiny,p.pos]

lemma at_root : AtRoot (initial z) k t d := by
  refine ⟨initial_bits (by have := p.large; omega) p.z_le,p.pos,p.eq,by linarith [p.t_hi],?_⟩
  have hs : Icc 1 z ⊆ Icc 1 k := Icc_subset_Icc_right p.z_le
  rw [rest,← sum_subset hs (by
    intro i hi hnot
    have := mem_Icc.mp hi
    simp only [mem_Icc] at hnot
    simp [scaled,initial,show ¬i ≤ z by omega])]
  have he : ∑ i ∈ Icc 1 z, scaled (initial z) t i = ∑ i ∈ Icc 1 z, t^i := by
    refine sum_congr rfl fun i hi => ?_
    simp [scaled,initial,(mem_Icc.mp hi).2]
  rw [he]
  apply mul_left_cancel₀ (by linarith [p.t_hi] : 1-t ≠ 0)
  rw [mul_sub,mul_one,mul_zero,geom_sum,p.root]
  linarith [p.eq]

lemma classical_share : share (initial z) k * (1+d)^(z+1) = 2*d := by
  rw [initial_share p.z_le,← p.eq, mul_pow, p.root, pow_succ (2:ℝ), div_pow, one_pow]
  field_simp

lemma share_close : d ≤ share (initial z) k ∧ share (initial z) k ≤ 2*d := by
  have hs := p.at_root.share_bounds.1
  have hh : 0 ≤ share (initial z) k := le_trans (by positivity) hs
  have hl := one_le_pow₀ (show 1 ≤ 1+d by linarith [p.pos]) (n := z+1)
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hh,
    mul_le_mul_of_nonneg_left (p.power_two (i := z+1) le_rfl) hh,p.classical_share]

lemma micro : d ≤ 1/10^6 := by linarith [p.tiny]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
