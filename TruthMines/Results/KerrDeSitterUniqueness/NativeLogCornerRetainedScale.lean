/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedPatch

/-! # Actual change of scale on a retained disc

The three integrands transform with their respective powers of the
radius: source and squared gradient have unchanged integrals, whereas
the gradient L1 integral acquires the inverse radius. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem retainedAffine_gradient {f : E₂→ℝ} {c z : E₂} {h : ℝ}
    (hh : 0<h) (hf : DifferentiableAt ℝ f (blowupAffine c h z)) :
    gradientMagnitude (f∘blowupAffine c h) z =
      h*gradientMagnitude f (blowupAffine c h z) := by
  unfold gradientMagnitude
  rw [(hf.hasFDerivAt.comp z (blowupAffine_hasFDerivAt c h z)).fderiv]
  have H : (fderiv ℝ f (blowupAffine c h z)).comp (h • ContinuousLinearMap.id ℝ E₂) =
      h • fderiv ℝ f (blowupAffine c h z) := by
    ext v
    simp
  rw [H,norm_smul,Real.norm_eq_abs,abs_of_pos hh]

theorem retainedAffine_laplacian {f : E₂→ℝ} {c z : E₂} {h R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball c R)) (hz : blowupAffine c h z ∈ ball c R) :
    Δ (f∘blowupAffine c h) z=h^2*Δ f (blowupAffine c h z) := by
  have E : f∘blowupAffine c h = blowupScalar f c h 1 0 := by
    funext v
    simp [blowupScalar]
  rw [E,blowupScalar_laplacian isOpen_ball hf hz,one_mul]

theorem retainedAffine_source_integral {f : E₂→ℝ} {c : E₂} {h R : ℝ} (hh : 0<h)
    (hf : ContDiffOn ℝ ∞ f (ball c (h*R))) :
    (∫ z in ball (0:E₂) R,-Δ (f∘blowupAffine c h) z) =
      ∫ z in ball c (h*R),-Δ f z := by
  rw [←blowupAffine_integral_ball (fun z=>-Δ f z) c hh R]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  change -Δ (f∘blowupAffine c h) z = h^2*(-Δ f (blowupAffine c h z))
  rw [retainedAffine_laplacian hf (blowupAffine_mem_ball hh hz)]
  ring

theorem retainedAffine_gradient_integral {f : E₂→ℝ} {c : E₂} {h R : ℝ} (hh : 0<h)
    (hf : ContDiffOn ℝ ∞ f (ball c (h*R))) :
    (∫ z in ball (0:E₂) R,gradientMagnitude (f∘blowupAffine c h) z) =
      h⁻¹*(∫ z in ball c (h*R),gradientMagnitude f z) := by
  rw [←blowupAffine_integral_ball (gradientMagnitude f) c hh R,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  rw [retainedAffine_gradient hh
    ((hf.contDiffAt (isOpen_ball.mem_nhds (blowupAffine_mem_ball hh hz))).differentiableAt (by simp))]
  field_simp [hh.ne']

theorem retainedAffine_energy_integral {f : E₂→ℝ} {c : E₂} {h R : ℝ} (hh : 0<h)
    (hf : ContDiffOn ℝ ∞ f (ball c (h*R))) :
    (∫ z in ball (0:E₂) R,(gradientMagnitude (f∘blowupAffine c h) z)^2) =
      ∫ z in ball c (h*R),(gradientMagnitude f z)^2 := by
  rw [←blowupAffine_integral_ball (fun z=>(gradientMagnitude f z)^2) c hh R]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  change (gradientMagnitude (f∘blowupAffine c h) z)^2 =
    h^2*(gradientMagnitude f (blowupAffine c h z))^2
  rw [retainedAffine_gradient hh
    ((hf.contDiffAt (isOpen_ball.mem_nhds (blowupAffine_mem_ball hh hz))).differentiableAt (by simp))]
  ring

theorem retainedAffine_smooth {f : E₂→ℝ} {c : E₂} {h R : ℝ} (hh : 0<h)
    (hf : ContDiffOn ℝ ∞ f (ball c (h*R))) :
    ContDiffOn ℝ ∞ (f∘blowupAffine c h) (ball (0:E₂) R) :=
  hf.comp (blowupAffine_smooth c h).contDiffOn (fun _ hz=>blowupAffine_mem_ball hh hz)

/-- Genuine integrability of the source and both first derivative integrands. -/
theorem retainedLocal_source_gradient_integrable {f : E₂→ℝ} {c : E₂} {r R : ℝ}
    (hr : 0<r) (hrR : r<R) (hf : ContDiffOn ℝ ∞ f (ball c R)) :
    IntegrableOn (fun z=>-Δ f z) (ball c r) ∧
    IntegrableOn (gradientMagnitude f) (ball c r) ∧
    IntegrableOn (fun z=>(gradientMagnitude f z)^2) (ball c r) := by
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension hr hrR hf
  have hg (z : E₂) (hz : z∈ball c r) : gradientMagnitude v z=gradientMagnitude f z := by
    have H : v=ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact he (ball_subset_closedBall hw)
    exact congrArg norm H.fderiv_eq
  exact ⟨(continuous_integrableOn_ball (laplacian_continuous hv).neg c r).congr_fun
      (fun z hz=>congrArg Neg.neg (hlap hz)) measurableSet_ball,
    (continuous_integrableOn_ball (gradientMagnitude_continuous hv) c r).congr_fun hg measurableSet_ball,
    (continuous_integrableOn_ball ((gradientMagnitude_continuous hv).pow 2) c r).congr_fun
      (fun z hz=>congrArg (fun t:ℝ=>t^2) (hg z hz)) measurableSet_ball⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
