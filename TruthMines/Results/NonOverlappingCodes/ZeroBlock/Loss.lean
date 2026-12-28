/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Fees

/-!
# Loss estimates for profiles that differ at an early index
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

namespace Family
variable (p : Family z k d t) (f : AtRoot D k u y)
variable (hl : d/10^4 ≤ y) (hh : y ≤ 10^4*d)
include p f hh

lemma stretch :
    1/4 ≤ (1-u)*(1+y)^(z+1)*(1-z*d) ∧ (1-u)*(1+y)^(z+1)*(1-z*d) ≤ 2 := by
  have hy := f.pos
  have ht := f.small_t (p.upper_y hh)
  have he : (1+y)^(z+1) ≤ 2 := by
    have hu := p.moderate hh
    have hv := one_add_mul_le_pow (show -2 ≤ -y by linarith [p.upper_y hh]) (z+1)
    rw [Nat.cast_succ] at hv
    have ha := mul_le_mul_of_nonneg_right hv (show 0 ≤ (1+y)^(z+1) by positivity)
    rw [← mul_pow] at ha
    have hx : 0 ≤ (1+-y)*(1+y) := mul_nonneg (by linarith [p.upper_y hh]) (by positivity)
    have hx' := pow_le_one₀ hx (by nlinarith : (1+-y)*(1+y) ≤ 1) (n := z+1)
    linarith only [ha,hx',mul_le_mul_of_nonneg_right hu (show 0 ≤ (1+y)^(z+1) by positivity)]
  have hh1 := one_le_pow₀ (show 1 ≤ 1+y by linarith) (n := z+1)
  have hu : 49/100 ≤ 1-u := by linarith
  have hu' : 1-u ≤ 1 := by linarith [f.lo]
  have hv : 0 ≤ 1-z*d := by linarith [p.unit_bounds]
  constructor
  · have := mul_le_mul hu hh1 (by norm_num) (by linarith)
    linarith only [mul_le_mul this p.unit_bounds.1 (by norm_num) (by linarith)]
  · have := mul_le_mul hu' he (by linarith) (by norm_num)
    linarith only [mul_le_mul this p.unit_bounds.2 hv (by norm_num)]

include hl
lemma lost_digit (hi : i ≤ z) (hi' : 1 ≤ i) (hx : D i = 0) :
    d^3 ≤ price z k d t y * mean D k u - share D k := by
  rw [charge_identity f p.z_le]
  have he := (p.scale_gap f.pos.le hh f.eq f.t_pos.le (f.small_t (p.upper_y hh))).1
  rw [← p.gap_eq f.eq f.pos.le] at he
  have ht := p.stretch f hh
  have hv : -8000*d^3 ≤ price z k d t y * balance z u - estimate z u y := by
    apply le_of_mul_le_mul_right _ (show 0 < (1-u)*(1+y)^(z+1)*(1-z*d) by linarith)
    linarith only [he,mul_le_mul_of_nonneg_left ht.1 (pow_nonneg p.pos.le 3)]
  linarith only [hv,p.charge_missing f hl hh hi hi' hx,pow_nonneg p.pos.le 3]

lemma extra_digit (he : ∀ i, 1 ≤ i → i ≤ z → D i = 1)
    (hi : z < i) (hi' : i ≤ k) (hx : D i = 1) :
    d*(1/2:ℝ)^i/16 ≤ price z k d t y * mean D k u - share D k := by
  have hr : u^i + (∑ j ∈ Icc 1 z, u^j) ≤ 1 := by
    have hs : ∑ j ∈ Icc 1 z, u^j = ∑ j ∈ Icc 1 z, scaled D u j := by
      refine sum_congr rfl fun j hj => ?_
      simp [scaled,he j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2]
    have ht := rest_diff (scaled D u) p.z_le
    rw [f.unit,sub_zero] at ht
    have hu := single_le_sum (s := Icc (z+1) k) (fun j _ => scaled_nonneg D f.t_pos.le j)
      (mem_Icc.mpr ⟨hi,hi'⟩)
    rw [← ht,scaled,hx,rest,Nat.cast_one,one_mul] at hu
    rw [hs]
    linarith
  have ht := f.small_t (p.upper_y hh)
  obtain ⟨g,s,hg,hg',_,_,hG,_⟩ := p.slopes f.eq f.t_pos.le ht
  have hv : (1-u)*u^i ≤ (1-g)*(d-y) := by
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-u by linarith),
      f.eq,geom_sum u z,hG]
  have hdy : y ≤ d := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (by linarith) (pow_nonneg f.t_pos.le _)).trans hv) (by linarith : 0 < 1-g))
  have hl' : (1/2:ℝ)^i/4 ≤ d-y := by
    have hv' := mul_le_mul (by linarith : 1/4 ≤ 1-u)
      (pow_le_pow_left₀ (by norm_num) f.lo i) (by positivity) (by linarith)
    linarith only [hv,hv',mul_nonneg hg (sub_nonneg.mpr hdy)]
  rw [charge_identity f p.z_le]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun j _ => p.charge_nonneg f hl hh j)
  have hu := (p.scale_gap f.pos.le hh f.eq f.t_pos.le ht).2 hdy
  rw [← p.gap_eq f.eq f.pos.le] at hu
  obtain ⟨hl1,hh1⟩ := p.stretch f hh
  apply le_of_mul_le_mul_right _ (show 0 < (1-u)*(1+y)^(z+1)*(1-z*d) by linarith)
  have hd := p.pos
  linarith only [hu,mul_le_mul_of_nonneg_left hl' hd.le,
    mul_le_mul_of_nonneg_left hh1 (show 0 ≤ d*(1/2:ℝ)^i by positivity)]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
