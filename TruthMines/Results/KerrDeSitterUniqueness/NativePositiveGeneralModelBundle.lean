/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveRiemannianBundle
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderCompleteness
import Mathlib.Tactic

/-! # Positive metric bundle in the original manifold model

The same finite-dimensional coercivity theorem used for the
self-model construction supplies the bounded unit ball on the
actual tangent spaces of an arbitrary real model with corners.
The bundle, smoothness and emetric are the genuine original
model objects, and their norm square is the given tensor.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle Bornology Manifold
open scoped Topology ContDiff Manifold Bundle ENNReal
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian

variable {E H M:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
  [TopologicalSpace H][TopologicalSpace M][ChartedSpace H M]
  (I:ModelWithCorners ℝ E H)[IsManifold I ∞ M]

/-- The genuine positive metric in the original model, with the
finite-dimensional bounded unit-ball condition. -/
def nativePositiveRiemannianMetric (g:PseudoRiemannianMetric I M)
    (hpos:∀p:M,∀u:TangentSpace I p,u≠0→0<g.form p u u):
    ContMDiffRiemannianMetric I ∞ E (fun p:M=>TangentSpace I p):=by
  refine ⟨g.form,g.symmetric,hpos,?_,g.smooth_form⟩
  intro p
  change IsVonNBounded ℝ {v:E|g.form p v v<1}
  let B:E→L[ℝ]E→L[ℝ]ℝ:=g.form p
  exact positive_form_unit_ball_bounded B (hpos p)

/-- The actual Riemannian bundle on the original tangent bundle. -/
@[instance_reducible] def nativePositiveRiemannianBundle (g:PseudoRiemannianMetric I M)
    (hpos:∀p:M,∀u:TangentSpace I p,u≠0→0<g.form p u u):
    RiemannianBundle (fun p:M=>TangentSpace I p):=
  ⟨(nativePositiveRiemannianMetric I g hpos).toRiemannianMetric⟩

/-- The declared bundle is smoothly Riemannian in exactly the
original atlas, without any model conversion. -/
theorem nativePositiveRiemannian_smooth (g:PseudoRiemannianMetric I M)
    (hpos:∀p:M,∀u:TangentSpace I p,u≠0→0<g.form p u u):
    letI:RiemannianBundle (fun p:M=>TangentSpace I p):=nativePositiveRiemannianBundle I g hpos
    IsContMDiffRiemannianBundle I ∞ E (fun p:M=>TangentSpace I p):=by
  let _ : RiemannianBundle (fun p:M=>TangentSpace I p):=nativePositiveRiemannianBundle I g hpos
  exact ⟨g.form,g.smooth_form,fun _ _ _=>rfl⟩

theorem nativePositiveRiemannian_inner (g:PseudoRiemannianMetric I M)
    (hpos:∀p:M,∀u:TangentSpace I p,u≠0→0<g.form p u u)(p:M)(u v:TangentSpace I p):
    letI:RiemannianBundle (fun p:M=>TangentSpace I p):=nativePositiveRiemannianBundle I g hpos
    inner ℝ u v=g.form p u v:=rfl

theorem nativePositiveRiemannian_norm_sq (g:PseudoRiemannianMetric I M)
    (hpos:∀p:M,∀u:TangentSpace I p,u≠0→0<g.form p u u)(p:M)(u:TangentSpace I p):
    letI:RiemannianBundle (fun p:M=>TangentSpace I p):=nativePositiveRiemannianBundle I g hpos
    ‖u‖^2=g.form p u u:=by
  let _ : RiemannianBundle (fun p:M=>TangentSpace I p):=nativePositiveRiemannianBundle I g hpos
  rw [←real_inner_self_eq_norm_sq,nativePositiveRiemannian_inner I g hpos]

/-- The actual Riemannian extended metric in the original model,
with the topology inherited from that very manifold. -/
@[instance_reducible] def nativePositiveRiemannianEMetric (g:PseudoRiemannianMetric I M)
    (hpos:∀p:M,∀u:TangentSpace I p,u≠0→0<g.form p u u)[T3Space M]:EMetricSpace M:=by
  letI:RiemannianBundle (fun p:M=>TangentSpace I p):=nativePositiveRiemannianBundle I g hpos
  letI:IsContMDiffRiemannianBundle I ∞ E (fun p:M=>TangentSpace I p):=
    nativePositiveRiemannian_smooth I g hpos
  exact EMetricSpace.ofRiemannianMetric I M

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian

namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

open TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
local notation "IX" => filledCylinderModel

/-- The genuine native positive tensor determines its own matching
bundle, and the established conditional time estimate gives the
distance lower bound in that very bundle. -/
theorem filledCylinder_nativePositive_time_lower {R m:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hpos:∀z:FilledCylinder,∀u:TangentSpace IX z,u≠0→0<G.form z u u)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (hσ:∀q∈(univ:Set ℝ)×ˢ Ioo 0 (Real.pi/2),m≤F.sigmaField q)
    (x y:FilledCylinder):
    letI:RiemannianBundle (fun z:FilledCylinder=>TangentSpace IX z):=nativePositiveRiemannianBundle IX G hpos
    ENNReal.ofReal (Real.exp m*|y.1-x.1|)≤riemannianEDist IX x y:=by
  let _ : RiemannianBundle (fun z:FilledCylinder=>TangentSpace IX z):=nativePositiveRiemannianBundle IX G hpos
  exact filledCylinder_time_riemannianEDist_lower F G hG hσ
    (nativePositiveRiemannian_norm_sq IX G hpos) x y

/-- Conditional completeness for the actual positive tensor,
with matching Riemannian data constructed rather than assumed.
The uniformity is explicitly that of the original model's
Riemannian emetric, not the product uniformity. -/
theorem filledCylinder_nativePositive_complete {R m:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hpos:∀z:FilledCylinder,∀u:TangentSpace IX z,u≠0→0<G.form z u u)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (hσ:∀q∈(univ:Set ℝ)×ˢ Ioo 0 (Real.pi/2),m≤F.sigmaField q):
    @CompleteSpace FilledCylinder (nativePositiveRiemannianEMetric IX G hpos).toUniformSpace:=by
  let _ : RiemannianBundle (fun z:FilledCylinder=>TangentSpace IX z):=nativePositiveRiemannianBundle IX G hpos
  let _ : IsContMDiffRiemannianBundle IX ∞ CylinderModel (fun z:FilledCylinder=>TangentSpace IX z):=
    nativePositiveRiemannian_smooth IX G hpos
  exact filledCylinder_conditional_complete F G hG hσ (nativePositiveRiemannian_norm_sq IX G hpos)

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
end
