module

public import TruthMines.Results.AffineTriples.Allowance

/-! # How the small-middle exception propagates -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

namespace Charge

theorem quadratic {W Z E : ℝ} (h : E ≤ 100*W - W^2/4000000000000000000) :
    Charge W Z E := by
  have hc : E ≤ 100*W := by linarith only [h, sq_nonneg W]
  rcases le_total W cutoff with hW | hW
  · exact of_small hW hc
  refine plain hc ?_
  unfold cutoff at hW
  unfold moderate
  have hw : 0 ≤ W := by linarith only [hW]
  linarith only [h, hW, mul_nonneg hw (sub_nonneg.mpr hW)]

theorem tiny {W Z E b : ℝ} (hw : 0 ≤ W) (hz : 1 ≤ Z)
    (bl : b ≤ 100*W-25) (bc : b ≤ ceiling)
    (h : E ≤ b - W*Z/1000000 + 9/4) : Charge W Z E := by
  have hp := mul_le_mul_of_nonneg_left hz hw
  have hl : E ≤ 100*W := by linarith only [h,bl,hp,hw]
  rcases le_total W cutoff with hW | hW
  · exact of_small hW hl
  unfold cutoff at hW
  exact ⟨hl,Or.inr ⟨by linarith only [h,bl,hp,hw], by linarith only [h,bc,hp,hW]⟩⟩

theorem large_partner {y z E : ℝ} (hy : 0 ≤ y) (hz : (10:ℝ)^16 ≤ z)
    (h : Charge y z E) : E ≤ moderate := by
  rcases h.2 with hm | h'
  · exact hm
  have he : E ≤ 0 := by linarith only [h'.1, mul_le_mul_of_nonneg_left hz hy]
  exact he.trans (by unfold moderate; positivity)

theorem inherit_large {W Z x y z E F : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hw : x+y = W)
    (hz : W ≤ 2000000*z) (hf : Charge y z F)
    (h : E ≤ F + 100*x - 20 - x*z/1000000) : Charge W Z E := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hy := hx0.trans hxy
  have hz0 : 0 ≤ z := by linarith only [hz,hw,hx0,hy]
  have hl : E ≤ 100*W := by linarith only [h,hf.1,hw,mul_nonneg hx0 hz0]
  rcases le_total W cutoff with hW | hW
  · exact of_small hW hl
  unfold cutoff at hW
  by_cases hlarge : (10:ℝ)^16 ≤ z
  · have hm := large_partner hy hlarge hf
    exact plain hl (by linarith only [h,hm,mul_le_mul_of_nonneg_left hlarge hx0,hx])
  · exact plain hl (by unfold moderate; linarith only [hl,hz,not_le.mp hlarge])

theorem inherit_small {W Z x y z E F : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hw : x+y = W)
    (hz : z ≤ Z) (hzW : z ≤ W) (hf : Charge y z F)
    (h : E ≤ F + 100*x - 20 - x*W/2000000 - W*(Z-z)/5) : Charge W Z E := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hw0 : 0 ≤ W := by linarith only [hw,hx0,hxy]
  have hh := mul_nonneg hw0 (sub_nonneg.mpr hz)
  have hl : E ≤ 100*W := by linarith only [h,hf.1,hw,mul_nonneg hx0 hw0,hh]
  rcases le_total W cutoff with hW | hW
  · exact of_small hW hl
  unfold cutoff at hW
  have dec : E + W*Z/100000000000000 ≤ F + y*z/100000000000000 := by
    have H := mul_le_mul_of_nonneg_left hzW hx0
    have H' := congrArg (fun r : ℝ => r*z) hw
    linarith only [h, H,H',hh,mul_le_mul_of_nonneg_left hW hx0,hx]
  rcases hf.2 with hm | ⟨h₁,h₂⟩
  · exact plain hl (by linarith only [h,hm,hh,mul_le_mul_of_nonneg_left hW hx0,hx])
  · exact ⟨hl,Or.inr ⟨by linarith only [dec,h₁,hw,hx], dec.trans h₂⟩⟩

end Charge

end TruthMines.Results.AffineTriples
