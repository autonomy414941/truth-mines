module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Convergent holomorphic line shifts with independently vanishing vertical ends. -/

@[expose] public section
set_option autoImplicit false

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval

namespace TruthMines.Core.Analysis.ContourShift

/-- One fully convergent contour shift for the tube extension: two
horizontal lines and decaying vertical ends, with no appeal to an
uncomputed integral over a boundary at infinity. -/
theorem horizontal_contour_shift (f : ℂ → ℂ) {y : ℝ} (hy : 0 ≤ y)
    (hf : DifferentiableOn ℂ f {z | z.im ∈ Icc 0 y})
    (h0 : Integrable (fun t : ℝ => f (t:ℂ))) (h1 : Integrable (fun t : ℝ => f (t+y*I)))
    (M : ℝ → ℝ) (hM : ∀ t v : ℝ, v ∈ Icc 0 y → ‖f (t+v*I)‖ ≤ M t)
    (hpos : Tendsto M atTop (𝓝 0)) (hneg : Tendsto M atBot (𝓝 0)) :
    (∫ t : ℝ, f (t:ℂ)) = ∫ t : ℝ, f (t+y*I) := by
  let F₀ (R : ℝ) := ∫ t : ℝ in -R..R, f (t:ℂ)
  let F₁ (R : ℝ) := ∫ t : ℝ in -R..R, f (t+y*I)
  let G (t : ℝ) := ∫ v : ℝ in 0..y, f (t+v*I)
  have hF₀ : Tendsto F₀ atTop (𝓝 (∫ t : ℝ, f (t:ℂ))) :=
    intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have hF₁ : Tendsto F₁ atTop (𝓝 (∫ t : ℝ, f (t+y*I))) :=
    intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have hG (t : ℝ) : ‖G t‖ ≤ M t*y := by
    simpa only [sub_zero,abs_of_nonneg hy] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v : ℝ => f (t+v*I))
        (a := 0) (b := y) (C := M t) fun v hv =>
          hM t v (by have hi := uIoc_subset_uIcc hv; rwa [uIcc_of_le hy] at hi))
  have hG₀ : Tendsto G atTop (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).mpr
    refine squeeze_zero (fun _ => norm_nonneg _) hG ?_
    simpa only [zero_mul] using hpos.mul_const y
  have hG₁ : Tendsto G atBot (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).mpr
    refine squeeze_zero (fun _ => norm_nonneg _) hG ?_
    simpa only [zero_mul] using hneg.mul_const y
  have hC (R : ℝ) : F₀ R-F₁ R + I•G R-I•G (-R) = 0 := by
    let z : ℂ := ⟨-R,0⟩
    let w : ℂ := ⟨R,y⟩
    have hr : DifferentiableOn ℂ f ([[z.re,w.re]] ×ℂ [[z.im,w.im]]) := by
      refine hf.mono (fun x hx => ?_)
      change x.im ∈ Icc 0 y
      have hv : x.im ∈ [[(0:ℝ),y]] := hx.2
      rwa [uIcc_of_le hy] at hv
    simpa only [z,w,F₀,F₁,G,ofReal_zero,zero_mul,add_zero] using
      integral_boundary_rect_eq_zero_of_differentiableOn f z w hr
  have hGp : Tendsto (fun R : ℝ => I • G R) atTop (𝓝 (I•(0:ℂ))) :=
    hG₀.const_smul I
  have hGn : Tendsto (fun R : ℝ => I • G (-R)) atTop (𝓝 (I•(0:ℂ))) :=
    (hG₁.comp tendsto_neg_atTop_atBot).const_smul I
  have hL := ((hF₀.sub hF₁).add hGp).sub hGn
  simp only [smul_zero,add_zero,sub_zero] at hL
  have he : Tendsto (fun R : ℝ => F₀ R-F₁ R + I•G R-I•G (-R)) atTop (𝓝 (0:ℂ)) :=
    tendsto_const_nhds.congr (fun R => (hC R).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hL he)

end TruthMines.Core.Analysis.ContourShift
