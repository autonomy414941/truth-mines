module

public import TruthMines.Results.VacuumCumulativeContinuation.RadialCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An extension estimate uniform in the thickness of the outer shell -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {t : ℝ} {U : Set Vec3} {f G : Vec3 → ℝ}

variable {r s : ℝ}

theorem cut_off (hr : 0 < r) (hs : r < s) (f : Vec3 → ℝ) {x : Vec3}
    (hx : x ∉ ballAt (-s)) : (taper r s * f) x = 0 := by
  have hn : s < ‖x‖ := by simpa [ballAt] using hx
  rw [Pi.mul_apply,taper_zero hr hs hn.le,zero_mul]

theorem vanish_div (hs : 0 < s) (hf : ContDiff ℝ 1 f)
    (he : ∀ x, ‖x‖ = s → f x = 0) :
    (body (-s)).total (spatialDiv (radial (-1) f)) = 0 := by
  rw [spatial_integral isOpen_univ (neg_lt_zero.mpr hs) (subset_univ _)
    (radial_reg (-1) hf.contDiffOn)]
  refine Eq.trans ((skin (-s)).congr (g := fun _ => 0) fun om _ => ?_) ?_
  · have hz := he (s • (om : Vec3)) (by simp [norm_smul,abs_of_pos hs])
    simp [restrictSide,radial,hz]
  · simp [CompactIntegral.total]

theorem gradient_exterior (s : ℝ) (hf : ∀ x ∉ ballAt (-s), f x = 0) :
    (body (-s)).total (fun x => ‖fderiv ℝ f x‖) = ∫ x, ‖fderiv ℝ f x‖ := by
  rw [body_eq]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : f =ᶠ[𝓝 x] fun _ => 0 := by
    have ho : IsOpen (ballAt (-s))ᶜ := Metric.isClosed_closedBall.isOpen_compl
    filter_upwards [ho.mem_nhds hx] with y hy using hf _ hy
  rw [h.fderiv_eq,fderiv_const_apply,norm_zero]

theorem extension_cost (hr : 0 < r) (hs : r < s) (hs' : s ≤ 2*r)
    (hu : IsOpen U) (hb : Metric.closedBall (0 : Vec3) s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hn : ∀ x, 0 ≤ f x) :
    (∫ x, ‖fderiv ℝ (taper r s * f) x‖) ≤ (body (-s)).total (layerCost r f) := by
  let u := taper r s * f
  have hu' : ContDiff ℝ 1 u := cut_reg hr hs hu hb hf
  have hb' : (body (-s)).carrier ⊆ U := by simpa [body,ballAt] using hb
  have h₁ : ContinuousOn (fun x => ‖fderiv ℝ u x‖) (body (-s)).carrier :=
    (hu'.continuous_fderiv one_ne_zero).norm.continuousOn
  have h₂ : ContinuousOn (spatialDiv (radial (-1) u)) (body (-s)).carrier :=
    (spatial_cont isOpen_univ (radial_reg (-1) hu'.contDiffOn)).mono (subset_univ _)
  have h₃ := (layer_cont r hu hf).mono hb'
  have h := (body (-s)).mono (h₁.add (h₂.const_mul r⁻¹)) h₃
    (fun x hx => layer_estimate hr hs hs' (by simpa [body,ballAt] using hx)
      (hn x) ((hf.contDiffAt (hu.mem_nhds (hb' hx))).differentiableAt one_ne_zero))
  have hv : ∀ x, ‖x‖ = s → u x = 0 := by
    intro x hx
    exact mul_eq_zero_of_left (taper_zero hr hs hx.ge) _
  change (body (-s)).total (fun x => ‖fderiv ℝ u x‖ + r⁻¹ * spatialDiv (radial (-1) u) x)
    ≤ _ at h
  rwa [(body (-s)).add h₁ (h₂.const_mul r⁻¹),(body (-s)).mul,
    vanish_div (hr.trans hs) hu' hv,mul_zero,add_zero,
    gradient_exterior s (f := u) (fun x => cut_off hr hs f)] at h

end TruthMines.Results.VacuumCumulativeContinuation
