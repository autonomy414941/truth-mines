module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Recovery between two concentric circles

We use this formula for an exponential composed with the Joukowski
map. Approximating each kernel by a finite geometric sum will control
both tails at once.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open Finset Real

variable {a b q : ℝ} {u : ℂ}

open Metric

def contour (q : ℝ) (g : ℂ → ℂ) := (2*π*Complex.I)⁻¹ * ∮ w in C(0,q), g w

def cauchy (f : ℂ → ℂ) (u w : ℂ) := f w * (w-u)⁻¹

variable {f : ℂ → ℂ}

def Smooth (f : ℂ → ℂ) := ∀ w, w ≠ 0 → DifferentiableAt ℂ f w

lemma Smooth.on_circle (hf : Smooth f) (hq : 0 < q) :
    ContinuousOn f (sphere 0 q) := by
  intro w hw
  have hw' : 0 < ‖w‖ := hq.trans_eq (mem_sphere_zero_iff_norm.mp hw).symm
  exact (hf w (norm_pos_iff.mp hw')).continuousAt.continuousWithinAt

lemma pole_continuous (hu : ‖u‖ = 1) (hq : q ≠ 1) :
    ContinuousOn (fun w => (w-u)⁻¹) (sphere 0 q) := by
  apply (continuousOn_id.sub continuousOn_const).inv₀
  intro w hw
  refine sub_ne_zero.mpr ?_
  change w ≠ u
  rintro rfl
  exact hq ((mem_sphere_zero_iff_norm.mp hw).symm.trans hu)

lemma Smooth.cauchy (hf : Smooth f) (hu : ‖u‖ = 1) (h : 0 < q) (hq : q ≠ 1) :
    CircleIntegrable (cauchy f u) 0 q :=
  ((hf.on_circle h).mul (pole_continuous hu hq)).circleIntegrable h.le

lemma integral_slope (hf : Smooth f) (hu : ‖u‖ = 1) (h : 0 < q) (hq : q ≠ 1) :
    (∮ w in C(0,q), dslope f u w) =
      (∮ w in C(0,q), cauchy f u w) - f u * ∮ w in C(0,q), (w-u)⁻¹ := by
  rw [← circleIntegral.integral_const_mul,
    ← circleIntegral.integral_sub (g := fun w => f u * (w-u)⁻¹) (hf.cauchy hu h hq)
      ((continuousOn_const.mul (pole_continuous hu hq)).circleIntegrable h.le)]
  apply circleIntegral.integral_congr h.le
  intro w hw
  have hne : w ≠ u := by
    rintro rfl
    exact hq ((mem_sphere_zero_iff_norm.mp hw).symm.trans hu)
  rw [dslope_of_ne _ hne,slope_def_field,div_eq_mul_inv,sub_mul]
  rfl

lemma annulus (hf : Smooth f) (hu : ‖u‖ = 1) (ha : 0 < a) (ha' : a < 1) (hb : 1 < b) :
    f u = contour b (cauchy f u) - contour a (cauchy f u) := by
  have h := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (c := (0 : ℂ)) (f := dslope f u) ha (ha'.le.trans hb.le) (Set.countable_singleton u)
    (by
      intro w hw
      have hw' : w ≠ 0 := by rintro rfl; exact hw.2 (mem_ball_self ha)
      apply ContinuousAt.continuousWithinAt
      by_cases he : w = u
      · subst w
        exact continuousAt_dslope_same.mpr (hf _ hw')
      exact (continuousAt_dslope_of_ne he).mpr (hf _ hw').continuousAt)
    (by
      intro w hw
      have hw' : w ≠ 0 := by rintro rfl; exact hw.1.2 (mem_closedBall_self ha.le)
      exact (differentiableAt_dslope_of_ne (show w ≠ u from hw.2)).mpr (hf w hw'))
  have h0 : (∮ w in C(0,a), (w-u)⁻¹) = 0 := by
    apply DiffContOnCl.circleIntegral_eq_zero ha.le
    have hh : DifferentiableOn ℂ (fun w => (w-u)⁻¹) (closedBall 0 a) := by
      apply (differentiableOn_id.sub_const _).inv
      intro w hw
      apply sub_ne_zero.mpr
      rintro rfl
      exact ha'.not_ge (hu ▸ mem_closedBall_zero_iff.mp hw)
    exact hh.diffContOnCl_ball (Set.Subset.refl _)
  rw [integral_slope hf hu (zero_lt_one.trans hb) hb.ne',integral_slope hf hu ha ha'.ne,
    h0,mul_zero,sub_zero,circleIntegral.integral_sub_inv_of_mem_ball
      (show u ∈ ball (0:ℂ) b by rwa [mem_ball_zero_iff,hu])] at h
  rw [contour,contour,← h]
  have hi : (2*π*Complex.I:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      Complex.I_ne_zero
  field_simp
  ring

end

end TruthMines.Results.HyperDeck
