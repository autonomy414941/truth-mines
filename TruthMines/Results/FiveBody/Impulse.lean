module

public import TruthMines.Results.FiveBody.Change
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Impulse during a passage with a monotone projection

A positive lower bound B on separation combines with the projection s to
give B² + s² ≤ 2D². An arctangent primitive controls inverse-square
impulses and inverse-fourth-power work on any subinterval of the pass.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real

variable {a b B W : ℝ} {D s : ℝ → ℝ}

private lemma atan_bound {d x v : ℝ} (hB : 0 < B) (hW : 0 < W)
    (hd : B ≤ d) (hx : |x| ≤ d) (hv : W ≤ v) :
    (B*W/2) * (1/d^2) ≤ 1/(1+(x/B)^2)*(v/B) := by
  have hd0 := hB.trans_le hd
  have he : B^2 + x^2 ≤ 2*d^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at this
    linarith [pow_le_pow_left₀ hB.le hd 2]
  rw [show 1/(1+(x/B)^2)*(v/B) = B*v/(B^2+x^2) by field_simp,
    show (B*W/2)*(1/d^2) = B*W/(2*d^2) by ring]
  have := hW.trans_le hv
  gcongr

lemma impulse_integral (hab : a ≤ b) (hB : 0 < B) (hW : 0 < W)
    (hc : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Icc a b, B ≤ D t)
    (hs : ∀ t ∈ Icc a b, |s t| ≤ D t)
    (hv : ∀ t ∈ Icc a b, ∃ d, HasDerivAt s d t ∧ W ≤ d) :
    (∫ t in a..b, 1/(D t)^2) ≤ 2*π/(B*W) := by
  have hn : ∀ t ∈ Icc a b, (D t)^2 ≠ 0 :=
    fun t ht => pow_ne_zero _ (hB.trans_le (hd t ht)).ne'
  have hu : (∫ t in a..b, B*W/2 * (1/(D t)^2)) ≤ arctan (s b/B) - arctan (s a/B) := by
    apply change_from_below (p := fun t => arctan (s t/B)) hab
      (continuousOn_const.mul (continuousOn_const.div (hc.pow 2) hn))
    intro t ht
    obtain ⟨d,hder,h⟩ := hv t ht
    exact ⟨_,(hder.div_const B).arctan,atan_bound hB hW (hd t ht) (hs t ht) h⟩
  rw [intervalIntegral.integral_const_mul] at hu
  rw [le_div_iff₀' (by positivity)]
  linarith only [hu,arctan_lt_pi_div_two (s b/B),neg_pi_div_two_lt_arctan (s a/B)]

lemma pass_work_integral (hab : a ≤ b) (hB : 0 < B) (hW : 0 < W)
    (hc : ContinuousOn D (Icc a b))
    (hd : ∀ t ∈ Icc a b, B ≤ D t)
    (hs : ∀ t ∈ Icc a b, |s t| ≤ D t)
    (hv : ∀ t ∈ Icc a b, ∃ d, HasDerivAt s d t ∧ W ≤ d) :
    (∫ t in a..b, 1/(D t)^4) ≤ 2*π/(B^3*W) := by
  have hint (k : ℕ) : IntervalIntegrable (fun t => 1/(D t)^k) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (hc.pow k) fun t ht => pow_ne_zero _ (hB.trans_le (hd t ht)).ne'
  have hu : (∫ t in a..b, 1/(D t)^4) ≤ (∫ t in a..b, (1/B^2)*(1/(D t)^2)) := by
    apply intervalIntegral.integral_mono_on hab (hint 4) ((hint 2).const_mul _)
    intro t ht
    have := hd t ht
    rw [div_mul_div_comm,one_mul]
    have := hB.trans_le this
    apply one_div_le_one_div_of_le (by positivity)
    rw [show (D t)^4 = (D t)^2 * (D t)^2 by ring]
    gcongr
  rw [intervalIntegral.integral_const_mul] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (impulse_integral hab hB hW hc hd hs hv)
    (by positivity)).trans_eq ?_)
  field_simp

lemma pass_duration {R : ℝ} (hab : a ≤ b) (hW : 0 < W)
    (hs : ∀ t ∈ Icc a b, |s t| ≤ R)
    (hv : ∀ t ∈ Icc a b, ∃ d, HasDerivAt s d t ∧ W ≤ d) :
    b - a ≤ 2*R/W := by
  rw [le_div_iff₀ hW]
  refine (increase_le_change hab hv).trans ?_
  linarith [(abs_le.mp (hs a (left_mem_Icc.mpr hab))).1,
    (abs_le.mp (hs b (right_mem_Icc.mpr hab))).2]

end TruthMines.FiveBody
