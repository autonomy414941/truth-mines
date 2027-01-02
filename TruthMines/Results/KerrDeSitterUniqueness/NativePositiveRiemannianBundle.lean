/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic

/-! # Positive smooth metric and the actual Riemannian length structure

The positive specialization of the existing smooth bilinear
pseudo-Riemannian metric determines the Mathlib Riemannian
bundle, not a second tangent bundle or distance model.
Finite-dimensional coercivity supplies the required bounded
unit ball. The actual norm used in path lengths is exactly
the square root of the original metric quadratic form. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle Bornology
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian

section FinitePositiveForm
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- True finite-dimensional coercivity of a positive quadratic form,
using the minimum on the compact unit sphere. -/
theorem positive_form_coercive (B:E→L[ℝ]E→L[ℝ]ℝ)
    (hpos:∀v:E,v≠0→0<B v v):
    ∃c:ℝ,0<c∧∀v:E,c*‖v‖^2≤B v v:=by
  have hnormalized(v:E)(hv:v≠0):‖v‖⁻¹•v∈sphere (0:E) 1:=by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  by_cases hS:(sphere (0:E) 1).Nonempty
  · have hcont:Continuous (fun v:E=>B v v):=B.continuous.clm_apply continuous_id
    obtain ⟨m,hm,hmmin⟩:=(isCompact_sphere (0:E) 1).exists_isMinOn hS hcont.continuousOn
    have hmne:m≠0:=by
      intro H;simp [H] at hm
    let c:=B m m
    have hc:0<c:=hpos m hmne
    refine ⟨c,hc,?_⟩
    intro v
    by_cases hv:v=0
    · simp [hv]
    · have J:=hmmin (hnormalized v hv)
      change c≤B (‖v‖⁻¹•v) (‖v‖⁻¹•v) at J
      rw [map_smul,map_smul B,smul_apply,smul_eq_mul,smul_eq_mul] at J
      have H:=mul_le_mul_of_nonneg_right J (show 0≤‖v‖^2 by positivity)
      have E0:‖v‖⁻¹*(‖v‖⁻¹*B v v)*‖v‖^2=B v v:=by
        field_simp [norm_ne_zero_iff.mpr hv]
      rwa [E0] at H
  · refine ⟨1,one_pos,?_⟩
    intro v
    have hv:v=0:=by
      by_contra H
      exact hS ⟨_,hnormalized v H⟩
    simp [hv]

theorem positive_form_unit_ball_bounded (B:E→L[ℝ]E→L[ℝ]ℝ)
    (hpos:∀v:E,v≠0→0<B v v):IsVonNBounded ℝ {v:E|B v v<1}:=by
  obtain ⟨c,hc,H⟩:=positive_form_coercive B hpos
  apply (NormedSpace.isVonNBounded_iff' ℝ).2
  refine ⟨Real.sqrt (1/c),?_⟩
  intro v hv
  have hR:0≤1/c:=by positivity
  have J:(Real.sqrt (1/c))^2=1/c:=Real.sq_sqrt hR
  have hv':B v v<1:=hv
  have hV:‖v‖^2≤1/c:=(le_div_iff₀ hc).2 (by linarith [H v])
  nlinarith [norm_nonneg v,Real.sqrt_nonneg (1/c)]

end FinitePositiveForm

section MetricBundle
variable {E M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)


/-- The actual positive metric bundle is the same smooth bilinear
form. The unit ball condition is geometric finite-dimensional coercivity. -/
def positiveRiemannianMetric (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v):
    ContMDiffRiemannianMetric I₀ ∞ E (fun p:M=>TangentSpace I₀ p):=by
  refine ⟨g.form,g.symmetric,hpos,?_,g.smooth_form⟩
  intro p
  change IsVonNBounded ℝ {v:E|g.form p v v<1}
  let B:E→L[ℝ]E→L[ℝ]ℝ:=g.form p
  exact positive_form_unit_ball_bounded B (hpos p)

/-- The true Mathlib Riemannian bundle constructed from the tensor. -/
@[instance_reducible] def positiveRiemannianBundle
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v):
    RiemannianBundle (fun p:M=>TangentSpace I₀ p):=
  ⟨(positiveRiemannianMetric g hpos).toRiemannianMetric⟩

theorem positiveRiemannian_inner (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)(p:M)(u v:TangentSpace I₀ p):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    inner ℝ u v=g.form p u v:=rfl

theorem positiveRiemannian_norm_sq (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)(p:M)(v:TangentSpace I₀ p):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    ‖v‖^2=g.form p v v:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  rw [←real_inner_self_eq_norm_sq,positiveRiemannian_inner g hpos]

/-- Actual Riemannian extended distance, with the original manifold topology. -/
@[instance_reducible] def positiveRiemannianEMetric
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    [T3Space M]:EMetricSpace M:=by
  letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  letI:IsContMDiffRiemannianBundle I₀ ∞ E (fun p:M=>TangentSpace I₀ p):=
    ⟨g.form,g.smooth_form,fun _ _ _=>rfl⟩
  exact EMetricSpace.ofRiemannianMetric I₀ M

end MetricBundle

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
