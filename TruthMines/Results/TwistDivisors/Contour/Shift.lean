module

public import TruthMines.Results.TwistDivisors.Contour.Regular

/-! # Moving the two Cauchy integrals and computing the jump -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch MeasureTheory TruthMines.Core.NumberTheory.Analytic.DirichletAFE

variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h) (V : Profile)

lemma no_cross (i : Twist) {z : ℂ} (hz : z.re < inner h ∨ h < z.re) :
    A.cauchy F V (inner h) i z = A.cauchy F V h i z := by
  obtain ⟨d, hd, hg⟩ : ∃ d : ℝ, 0 < d ∧ ∀ w : ℂ, inner h ≤ w.re → w.re ≤ h →
      d ≤ ‖z-w‖ := by
    rcases hz with hz | hz
    · refine ⟨_,sub_pos.mpr hz,fun w hw _ => le_trans ?_ (abs_re_le_norm _)⟩
      rw [sub_re, ← abs_neg, neg_sub]
      exact (sub_le_sub hw le_rfl).trans (le_abs_self _)
    · refine ⟨_,sub_pos.mpr hz,fun w _ hw => le_trans ?_ (abs_re_le_norm _)⟩
      rw [sub_re]
      exact (sub_le_sub_left hw _).trans (le_abs_self _)
  refine (vertical_shift_regular (F := fun w => A.jump F V i w / (z-w))
    A.inner_lt.le (div_nonneg zero_le_two hd.le) ?_ ?_).2.2
  · intro w hw
    exact ((A.jump_diff F V i (A.inner_pos.trans_le hw.1) hw.2).div
      (differentiableAt_const _ |>.sub differentiableAt_id)
      (norm_pos_iff.mp (hd.trans_le (hg _ hw.1 hw.2)))).differentiableWithinAt
  · intro w hw hw'
    rw [norm_div, div_right_comm 2]
    refine div_le_div₀ (by positivity) ?_ hd (hg w hw hw')
    exact (A.jump_decay F V i hw hw').trans (div_le_div_of_nonneg_left zero_le_two
      (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _))

lemma translated (i : Twist) (z : ℂ) (c : ℝ) :
    verticalIntegral (fun u => -A.jump F V i (z+u)/u) (c - z.re) = A.cauchy F V c i z := by
  rw [verticalIntegral,cauchy, ← integral_add_left_eq_self
    (fun t => A.jump F V i (pt c t) / (z - pt c t)) z.im]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  change -A.jump F V i (z+pt (c-z.re) t) / pt (c-z.re) t = _
  dsimp only
  have he : pt c (z.im+t) = z + pt (c-z.re) t := by
    apply Complex.ext <;> simp
  rw [he,sub_add_cancel_left,div_neg,neg_div]

lemma crosses (i : Twist) {z : ℂ} (hz : inner h < z.re) (hz' : z.re < h) :
    A.cauchy F V (inner h) i z = A.cauchy F V h i z + A.jump F V i z := by
  have hh := A.inner_pos
  have h₁ : -2 < inner h - z.re := by linarith [A.width]
  have hF (u : ℂ) (hu : inner h - z.re ≤ u.re) (hu' : u.re ≤ h - z.re) :
      inner h ≤ (z+u).re ∧ (z+u).re ≤ h := by
    rw [add_re]
    constructor <;> linarith
  have sh := vertical_shift_single_pole (F := fun u => -A.jump F V i (z+u))
    h₁ (sub_neg.mpr hz) (sub_pos.mpr hz')
    (show 0 ≤ 2 * (1 + |z.im|)^2 by positivity) (by
      intro u hu
      have hb := hF u hu.1 hu.2
      exact ((A.jump_diff F V i (hh.trans_le hb.1) hb.2).comp u
        (differentiableAt_id.const_add z)).neg.differentiableWithinAt) (by
      intro u hu hu'
      have hb := hF u hu hu'
      rw [norm_neg]
      refine (A.jump_decay F V i hb.1 hb.2).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow, add_im]
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      apply pow_le_pow_left₀ (by positivity)
      have hab := abs_sub_le (z.im+u.im) 0 z.im
      rw [add_sub_cancel_left,sub_zero,zero_sub,abs_neg] at hab
      nlinarith [abs_nonneg z.im, mul_nonneg (abs_nonneg z.im) (abs_nonneg (z.im+u.im))])
  have he := sh.2.2
  rw [A.translated F V i, A.translated F V i,add_zero] at he
  linear_combination (norm := ring) -he

lemma outside (i : Twist) {z : ℂ} (hz : h < z.re) :
    A.paired F V (inner h) i z = A.paired F V h i z := by
  rw [paired, paired, A.no_cross F V i (.inr hz), A.no_cross F V (dual i)
    (z := -z) (.inl (by rw [neg_re]; linarith [A.inner_pos,A.pos]))]

lemma between (i : Twist) {z : ℂ} (hz : inner h < z.re) (hz' : z.re < h) :
    A.paired F V (inner h) i z = A.paired F V h i z + A.jump F V i z := by
  rw [paired, paired, A.crosses F V i hz hz', A.no_cross F V (dual i)
    (z := -z) (.inl (by rw [neg_re]; linarith [A.inner_pos]))]
  ring

end TruthMines.Results.TwistDivisors.Boundary.System
