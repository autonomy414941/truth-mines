module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PairedScoreNumbers
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBalancedSeam
import Mathlib.Tactic

/-!
# Absolute seam prices from the discrepancy between two fillings

The mixed mass and the two single replacements are normalized by
the long partition function. The two Bennett covariances will be
priced individually even when the two means differ.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

open _root_.MeasureTheory

variable {t p q f : ℝ}

/-- Normalized short mass t, four times the two normalized
single-insertion masses p and q, and eight times the joint mass f. -/
structure Prices (t p q f : ℝ) : Prop where
  cap : t ≤ 1.004933^2
  p_le : p ≤ 1+t
  q_le : q ≤ 1+t
  hi : p+q ≤ 4
  lo : 3.99999998 ≤ p+q
  near : 1000*|p-q| ≤ 500000*(4-p-q)+2*(1+t)-p-q
  both : p+q-(1+t) ≤ f
  left : f ≤ p
  right : f ≤ q

/-- The ratio before subtracting one in the short ensemble. -/
def gain (t p q f : ℝ) := 2*t*f/(p*q)

/-- Sum of the absolute values of the two contributions in the
relative covariance identity. -/
def total (t p q f : ℝ) := |gain t p q f-1|+|gain t p q f-t|

namespace Prices

theorem range (h : Prices t p q f) :
    0.99999999 ≤ t ∧ t ≤ 1.00989034 ∧ 1.99998 ≤ p ∧ 1.99998 ≤ q ∧
      |p-q| ≤ 0.00003 ∧ 0 < f := by
  have ht : 0.99999999 ≤ t := by linarith only [h.p_le,h.q_le,h.lo]
  have ha : |p-q| ≤ 0.00003 := by linarith only [h.lo,h.near,h.cap]
  obtain ⟨x,y⟩ := abs_le.mp ha
  exact ⟨ht,by linarith only [h.cap],by linarith only [h.lo,x],
    by linarith only [h.lo,y],ha,by linarith only [h.lo,h.both,h.cap]⟩

theorem gain_upper (h : Prices t p q f) : gain t p q f ≤ t+0.000000006 := by
  obtain ⟨ht,hu,hp,hq,-,hf⟩ := h.range
  have ht' : 0 < t := by linarith
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  rw [gain,div_le_iff₀ (by positivity : 0 < p*q)]
  rcases le_total p q with hi|hi
  · have hm : 2*t ≤ (t+0.000000006)*q := by
      have hq0 : 1.99999999 ≤ q := by linarith only [h.lo,hi]
      nlinarith only [hu,mul_le_mul_of_nonneg_left hq0
        (by positivity : 0 ≤ t+0.000000006)]
    nlinarith only [mul_le_mul_of_nonneg_right hm hp'.le,
      mul_le_mul_of_nonneg_left h.left ht'.le]
  have hm : 2*t ≤ (t+0.000000006)*p := by
    have hp0 : 1.99999999 ≤ p := by linarith only [h.lo,hi]
    nlinarith only [hu,mul_le_mul_of_nonneg_left hp0
      (by positivity : 0 ≤ t+0.000000006)]
  nlinarith only [mul_le_mul_of_nonneg_right hm hq'.le,
    mul_le_mul_of_nonneg_left h.right ht'.le]

theorem gain_lower (h : Prices t p q f) : 1+t-0.0001 ≤ 2*gain t p q f := by
  obtain ⟨ht,hu,hp,hq,-,hf⟩ := h.range
  have ht' : 0 < t := by linarith
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  have hpq : p*q ≤ 4 := by
    nlinarith only [sq_nonneg (p-q),pow_le_pow_left₀ (by positivity) h.hi 2]
  have hh : 1+t-0.0001 ≤ t*f := by
    have he : 2.99999998-t ≤ f := by linarith only [h.lo,h.both]
    nlinarith only [mul_le_mul_of_nonneg_left he ht'.le,
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu),hu]
  rw [gain,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < p*q)]
  nlinarith only [hh,mul_le_mul_of_nonneg_left hpq (by linarith : 0 ≤ 1+t-0.0001)]

theorem price (h : Prices t p q f) : total t p q f ≤ 0.009891 := by
  obtain ⟨ht,hu,-⟩ := h.range
  unfold total
  rcases le_total 1 (gain t p q f) with ha|ha <;>
    rcases le_total t (gain t p q f) with hb|hb
  · rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith only [hu,h.gain_upper]
  · rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonpos (sub_nonpos.mpr hb)]
    linarith only [hu]
  · rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith only [ht]
  rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos (sub_nonpos.mpr hb)]
  linarith only [h.gain_lower]

theorem minimum_price (h : Prices t p q f) :
    0.495 ≤ min p q/(4*t) ∧
      total t p q f * (max p q / min p q) ≤ 0.009892 := by
  obtain ⟨ht,hu,hp,hq,ha,-⟩ := h.range
  have ht' : 0 < t := by linarith
  have hm := le_min hp hq
  have hm' : 0 < min p q := by linarith only [hm]
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < 4*t)]
    linarith only [hm,hu]
  have he : max p q / min p q ≤ 1.00002 := by
    obtain ⟨ha,hb⟩ := abs_le.mp ha
    rw [div_le_iff₀ hm']
    rcases le_total p q with hs|hs
    · rw [max_eq_right hs,min_eq_left hs]
      linarith only [hp,ha]
    rw [max_eq_left hs,min_eq_right hs]
    linarith only [hq,hb]
  exact (mul_le_mul h.price he (div_nonneg
    (hm'.trans_le min_le_max).le hm'.le) (by norm_num)).trans (by norm_num)

end Prices

end TruthMines.Core.MeasureTheory.GaugeTheory.Bennett
