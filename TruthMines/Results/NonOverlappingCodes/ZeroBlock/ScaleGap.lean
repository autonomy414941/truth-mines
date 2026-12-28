/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Slope

/-!
# Optimizing the comparison with signed adjustments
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

lemma height_lower (hy : 0 ≤ y) (hy' : y ≤ 10^4*d) (hu : 2*u=1+y)
    (h0 : 0 ≤ u) (h1 : u ≤ 51/100) : 9/10 ≤ height z u y := by
  obtain ⟨g,s,_,_,hl,hh,_,he⟩ := p.slopes hu h0 h1
  have hd := p.pos
  have hs : s ≤ 0 := by linarith [p.z_big]
  linarith only [he,mul_nonpos_of_nonpos_of_nonneg hs hd.le,
    mul_le_mul_of_nonneg_right hl hy,mul_le_mul_of_nonneg_left hy'
      (show 0 ≤ (z:ℝ)+1 by positivity),p.kd,hd]

omit p in
private lemma combine {A B F G r : ℝ} (h1 : 0 ≤ 1-d) (ha : A = 1-z*d+s*(y-d))
    (hb : B = d+g*(y-d)) (h : 9/10 ≤ A)
    (h2 : 1/100 ≤ (1-d)*A/32 + (1-d)*s*d*r + d*(1-z*d)*g)
    (hf : d^2+r*d*(y-d)+(y-d)^2/32 ≤ d^2*F)
    (hG : G = d*(1-d)*A*F - (1-z*d)*y*(1-B)) :
    d*linear z d s g r*(y-d)+(y-d)^2/100 ≤ d*G := by
  have hm := mul_le_mul_of_nonneg_left hf (mul_nonneg h1 (by linarith : 0 ≤ A))
  have hh := mul_le_mul_of_nonneg_right h2 (sq_nonneg (y-d))
  rw [hG,hb,ha]
  rw [ha] at hm hh
  unfold linear
  linarith only [hm,hh]

lemma scale_gap (hy : 0 ≤ y) (hy' : y ≤ 10^4*d) (hu : 2*u=1+y)
    (h0 : 0 ≤ u) (h1 : u ≤ 51/100) :
    (-2000*d^3 ≤ scaleGap z k d u y) ∧
    (y ≤ d → (d-y)*d/2 ≤ scaleGap z k d u y) := by
  obtain ⟨g,s,hgl,hgu,hl,hh,hg,he⟩ := p.slopes hu h0 h1
  have h := p.height_lower hy hy' hu h0 h1
  have hd := p.pos
  have hs := p.linear_bounds hl hh hgl hgu
  have hu' := combine (by linarith [p.tiny]) he hg h (p.second_coeff hl hgl h)
    (p.quadratic hy (m := k+z+1) (by omega) le_rfl) (show scaleGap z k d u y = _ from rfl)
  have hlo (hn : y ≤ d) : (d-y)*d/2 ≤ scaleGap z k d u y := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hu',sq_nonneg (y-d),
      mul_le_mul_of_nonpos_right hs.2 (show d*(y-d) ≤ 0 from
        mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr hn))]
  refine ⟨?_,hlo⟩
  rcases le_total y d with h' | h'
  · linarith only [hlo h',pow_nonneg hd.le 3,mul_nonneg (sub_nonneg.mpr h') hd.le]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hu',sq_nonneg (y-d-400*d^2),pow_nonneg hd.le 4,
    mul_le_mul_of_nonneg_right hs.1 (mul_nonneg hd.le (sub_nonneg.mpr h'))]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
