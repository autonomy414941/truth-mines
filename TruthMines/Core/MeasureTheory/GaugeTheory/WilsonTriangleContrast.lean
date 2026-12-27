module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTriangle

/-!
# Relative cubic contrasts on three copies

The signed numerator and its positive normalization use only graphs
on three steps. The sixth power enters solely in the operator bound.
The numerical example leaves one thousandth in the logarithm of the
squared ratio for matching the original Wilson law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit.Triangle

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SlabTriangle
open WilsonShapeTwo WilsonBallBridge.Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : Pair} {T : H →L[ℂ] H} {e : H} {l x d f : ℝ}

/-- Unsigned sum over equality and independent-copy choices at three
vertices. The common factor from the two labels cancels. -/
def unsigned (T : H →L[ℂ] H) (e : H) (z : ℝ) : ℝ :=
  z + 3 * trial T (T e) + 3 * trial T e * ‖T e‖^2 + trial T e ^ 3

theorem unsigned_le (h : Triangle Q T e l) (z : ℝ) :
    unsigned T e z ≤ z + 7*l^3 := by
  have hl := h.nonneg
  have hr := rayleigh_of_norm h.norm
  have ha := hr e
  rw [h.unit, one_pow, mul_one] at ha
  have hn := h.norm e
  rw [h.unit, mul_one] at hn
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hl
  have hq := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖T e‖)
  have hc := (Odd.strictMono_pow (by decide : Odd 3)).monotone ha
  unfold unsigned
  linarith only [hp, hq, hc, hr (T e)]

theorem contrast (h : Triangle Q T e l) (hd : 0 ≤ d) (hd' : d < 1)
    (hc : centered T e Q.small ≤ d * unsigned T e Q.small)
    (hb : 8*d ≤ x*(1-d)) :
    Q.small^2 / Q.big ≤ (1+x)^2 := by
  apply h.short_ratio
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd')
  have hsub := sub_cube_le h.unit h.symm (rayleigh_of_norm h.norm) Q.small
  have hu := mul_le_mul_of_nonneg_left (h.unsigned_le Q.small) hd
  linarith only [hsub, hc, hu, mul_le_mul_of_nonneg_right hb (pow_nonneg h.nonneg 3)]

theorem near_three_contrast {N s : ℕ} [NeZero s] {β : ℝ} (hβ : 0 ≤ β)
    (hm : Match ((adjacent 3 0.00255).pair N β s) Q f)
    (hf : f ≤ 0.001) (h : Triangle Q T e l)
    (hc : centered T e Q.small ≤ (1/4000) * unsigned T e Q.small) :
    seam N β (3*s) ≤ 0.03 := by
  apply near_three_of_match hβ hm
    (h.contrast (by norm_num) (by norm_num) hc (by norm_num : 8*(1/4000:ℝ) ≤
      (8/3999)*(1-1/4000)))
  have hx := (Real.exp_le_exp.mpr hf).trans
    (Real.exp_bound' (x := 0.001) (by norm_num) (by norm_num) (n := 4) (by decide))
  apply (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit.Triangle
