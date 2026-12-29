/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Adjustment

/-!
# A strict cost for omitting an early digit
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

namespace Family
variable (p : Family z k d t)
include p

lemma upper_y (hh : y ≤ 10^4*d) : y ≤ 1/10^6 := by linarith [p.tiny]

lemma moderate (hh : y ≤ 10^4*d) : ((z:ℝ)+1)*y ≤ 1/10 := by
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (z:ℝ)+1 by positivity),p.kd]

lemma early_fee (hl : d/10^4 ≤ y) (hh : y ≤ 10^4*d) (hi : i ≤ z) :
    fee z y (price z k d t y) i ≤ -10^6*d^2 := by
  have hn : (i:ℝ) ≤ z := by exact_mod_cast hi
  have hd := p.pos
  have hy : 0 ≤ y := by linarith
  have hu := disc_early hy (show i ≤ z+1 by omega) (by push_cast; linarith [p.moderate hh])
  rw [Nat.cast_succ] at hu
  have hx := p.price_margin hl hh
  have hz : (1:ℝ) ≤ z+1-i := by linarith
  have hp := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ (z:ℝ)+1-i)
  have he := mul_nonneg (show 0 ≤ (z:ℝ)+1-i by linarith)
    (show 0 ≤ ((i:ℝ)+1)*y^2 by positivity)
  unfold fee
  linarith only [hu,hp,he,mul_le_mul_of_nonneg_right hz (sq_nonneg d)]

lemma late_fee (hl : d/10^4 ≤ y) (hh : y ≤ 10^4*d) (hi : z < i) :
    0 ≤ fee z y (price z k d t y) i := by
  have hn : (z:ℝ)+1 ≤ i := by exact_mod_cast hi
  have hd := p.pos
  have hy : 0 ≤ y := by linarith
  have hu := disc_late hy (show z+1 ≤ i by omega) (by push_cast; linarith [p.moderate hh])
  rw [Nat.cast_succ] at hu
  have hx : y-((z:ℝ)+1)*y^2/2 ≤ price z k d t y := by
    linarith only [p.price_margin hl hh,sq_nonneg d,
      show 0 ≤ ((z:ℝ)+1)*y^2 by positivity]
  unfold fee
  linarith only [hu,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hn)]

variable (f : AtRoot D k u y) (hl : d/10^4 ≤ y) (hh : y ≤ 10^4*d)
include f hl hh

lemma charge_nonneg (i : ℕ) : 0 ≤ charge D z u y (price z k d t y) i := by
  unfold charge
  rcases le_or_gt i z with hi|hi
  · have hs : scaled D u i ≤ scaled (initial z) u i := by
      rw [scaled,scaled,initial,ite_eq_left hi,Nat.cast_one,one_mul]
      exact mul_le_of_le_one_left (pow_nonneg f.t_pos.le _) (by exact_mod_cast f.cap i)
    exact mul_nonneg_of_nonpos_of_nonpos
      (by linarith only [p.early_fee hl hh hi,sq_nonneg d]) (sub_nonpos.mpr hs)
  refine mul_nonneg (p.late_fee hl hh hi) (sub_nonneg.mpr ?_)
  simpa [scaled,initial,hi.not_ge] using scaled_nonneg D f.t_pos.le i

lemma charge_missing (hi : i ≤ z) (hi' : 1 ≤ i) (hx : D i = 0) :
    10^6*d^3 ≤ ∑ j ∈ Icc 1 k, charge D z u y (price z k d t y) j := by
  have he := single_le_sum (s := Icc 1 k) (fun j _ => p.charge_nonneg f hl hh j)
    (mem_Icc.mpr ⟨hi',hi.trans p.z_le⟩)
  refine le_trans ?_ he
  rw [charge,scaled,scaled,hx,initial,ite_eq_left hi]
  have hu : d ≤ u^i := calc
    d ≤ share (initial z) k := p.share_close.1
    _ = (1/2:ℝ)^z := initial_share p.z_le
    _ ≤ (1/2:ℝ)^i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) f.lo _
  norm_num
  linarith only [mul_le_mul_of_nonneg_right (p.early_fee hl hh hi) (pow_nonneg f.t_pos.le i),
    mul_le_mul_of_nonneg_left hu (sq_nonneg d)]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
