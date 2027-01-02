/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSpatialSubstatic
public import TruthMines.Results.KerrDeSitterUniqueness.NativeComparisonPoint
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalFocusing
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalFocusing
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalMovingFrame
import Mathlib.Tactic

/-! # Actual warped spatial mean curvature and the lapse-flow identity

In the native horizontal metric Q, the ordinary oriented unit tangent
and normal are the existing conformal moving frame. The two principal
curvatures of a rotational surface are its horizontal normal curvature
and the logarithmic normal derivative of the actual axial radius.
The native warped Ricci and Hessian contractions give the Jacobi identity.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

abbrev lapseTangent (S : Space) (θ : OrbitPlane→ℝ) := tangentFrame S.μ S.a θ
abbrev lapseNormal (S : Space) (θ : OrbitPlane→ℝ) := normalFrame S.μ S.a θ

/-- The meridional principal curvature with the sign of the outward normal. -/
def lapseMeridianCurvature (S : Space) (θ : OrbitPlane→ℝ) (q : OrbitPlane) : ℝ :=
  frameD (lapseNormal S θ) S.a q - frameD (lapseTangent S θ) θ q

/-- The angular principal curvature of the same warped surface. -/
def lapseAngularCurvature (S : Space) (θ : OrbitPlane→ℝ) (q : OrbitPlane) : ℝ :=
  frameD (lapseNormal S θ) S.V q/S.V q

def lapseMeanCurvature (S : Space) (θ : OrbitPlane→ℝ) (q : OrbitPlane) : ℝ :=
  lapseMeridianCurvature S θ q + lapseAngularCurvature S θ q

def lapseSecondFormSq (S : Space) (θ : OrbitPlane→ℝ) (q : OrbitPlane) : ℝ :=
  lapseMeridianCurvature S θ q^2 + lapseAngularCurvature S θ q^2

def lapseNormalRicci (S : Space) (θ : OrbitPlane→ℝ) (q : OrbitPlane) : ℝ :=
  ∑ i : OrbitSlot, ∑ j : OrbitSlot,
    lapseNormal S θ q i * spatialBaseRicci S q i j * lapseNormal S θ q j

def lapseNormalSubstatic (S : Space) (θ : OrbitPlane→ℝ) (q : OrbitPlane) : ℝ :=
  ∑ i : OrbitSlot, ∑ j : OrbitSlot,
    lapseNormal S θ q i * spatialSubstaticBase S q i j * lapseNormal S θ q j

/-- Intrinsic Laplacian on the rotational surface for a circle-invariant scalar.
The angular contribution is the logarithmic tangential radius derivative. -/
def lapseSurfaceLap (S : Space) (θ : OrbitPlane→ℝ) (f : OrbitPlane→ℝ)
    (q : OrbitPlane) : ℝ :=
  frameD (lapseTangent S θ) (frameD (lapseTangent S θ) f) q +
    frameD (lapseTangent S θ) S.V q / S.V q * frameD (lapseTangent S θ) f q

private theorem raw_lapse_hess_eq (S : Space) (f : OrbitPlane→ℝ) (i j : OrbitSlot)
    (q : OrbitPlane) :
    horizHess S f i j q = orbitHess (conformalBase S.μ S.a) f i j q := by
  unfold horizHess orbitHess horizGamma horizontalΓ
  rw [NativeCircular.Q_comparison S]

private theorem raw_lapse_ric_eq (S : Space) (q : OrbitPlane) (i j : OrbitSlot) :
    horizRic S q i j = horizontalRic (conformalBase S.μ S.a) q i j := by
  have eg : horizGamma S = horizontalΓ (conformalBase S.μ S.a) := by
    unfold horizGamma horizontalΓ;rw [NativeCircular.Q_comparison S]
  simp only [horizRic,eg,horizontalRic,Fin.sum_univ_two]
  ring

private theorem lapseNormal_unit (S : Space) (θ : OrbitPlane→ℝ) (q : OrbitPlane) :
    (∑ i : OrbitSlot, ∑ j : OrbitSlot,
      lapseNormal S θ q i * Q S q i j * lapseNormal S θ q j) = 1 := by
  have hm := S.μ_pos.ne'
  have he : Real.exp (2*S.a q) * Real.exp (-S.a q)^2 = 1 := by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    convert Real.exp_zero using 1
    push_cast
    ring
  calc
    _ = Real.exp (2*S.a q)*Real.exp (-S.a q)^2*
        (Real.sin (θ q)^2+Real.cos (θ q)^2) := by
      simp only [Fin.sum_univ_two,Q,CircularNative.sym2,lapseNormal,normalFrame]
      norm_num
      field_simp [hm]
      exact Real.sin_sq_add_cos_sq (θ q)
    _ = 1 := by rw [he,Real.sin_sq_add_cos_sq,mul_one]

private theorem lapseNormal_baseRic (S : Space) (θ : OrbitPlane→ℝ) (q : OrbitPlane) :
    (∑ i : OrbitSlot, ∑ j : OrbitSlot,
      lapseNormal S θ q i * horizRic S q i j * lapseNormal S θ q j) =
    -Real.exp (-2*S.a q)*conformalLaplacian S.μ S.a q := by
  have hm := S.μ_pos.ne'
  have hr (i j : OrbitSlot) := conformal_base_ric hm (S.a_smooth.contDiffAt.of_le (by simp)) (p:=q) i j
  have he : Real.exp (-2*S.a q) = Real.exp (-S.a q)^2 := by
    rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  calc
    _ = -(Real.exp (-S.a q)^2*conformalLaplacian S.μ S.a q)*
        (Real.sin (θ q)^2+Real.cos (θ q)^2) := by
      simp only [raw_lapse_ric_eq,hr,Fin.sum_univ_two,lapseNormal,normalFrame]
      norm_num
      field_simp [hm]
      linear_combination -(conformalLaplacian S.μ S.a q) * Real.sin_sq_add_cos_sq (θ q)
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one,he];ring

private theorem lapseNormal_hess (S : Space) {θ f : OrbitPlane→ℝ} {q : OrbitPlane}
    (hθ : DifferentiableAt ℝ θ q) (hf : ContDiffAt ℝ 2 f q) :
    (∑ i : OrbitSlot, ∑ j : OrbitSlot,
      lapseNormal S θ q i * horizHess S f i j q * lapseNormal S θ q j) =
      frameD (lapseNormal S θ) (frameD (lapseNormal S θ) f) q +
        (frameD (lapseNormal S θ) θ q+frameD (lapseTangent S θ) S.a q) *
          frameD (lapseTangent S θ) f q := by
  have ha := S.a_smooth.differentiable (by simp) q
  let N := lapseNormal S θ
  let T := lapseTangent S θ
  have dN (i:OrbitSlot) := (frame_component_differentiable S.μ ha hθ i).2
  have C0 := normal_frame_acceleration S.μ_pos.ne' ha hθ 0
  have C1 := normal_frame_acceleration S.μ_pos.ne' ha hθ 1
  dsimp only at C0 C1
  rw [moving_second (V:=N) (W:=N) dN hf]
  simp only [raw_lapse_hess_eq,Fin.sum_univ_two,orbitHess] at *
  simp only [lapseTangent,lapseNormal,frameD] at C0 C1 ⊢
  dsimp only [N,T]
  linear_combination -C0*orbitD 0 f q-C1*orbitD 1 f q

private theorem lapseHorizontal_dot_frame (S : Space) (θ f g : OrbitPlane→ℝ) (q : OrbitPlane) :
    spatialHorizontalDot S f g q =
      frameD (lapseTangent S θ) f q*frameD (lapseTangent S θ) g q +
      frameD (lapseNormal S θ) f q*frameD (lapseNormal S θ) g q := by
  have he : (Real.exp (2*S.a q))⁻¹=Real.exp (-S.a q)^2 := by
    rw [←Real.exp_neg,←Real.exp_nat_mul];congr 1;push_cast;ring
  calc
    _ = Real.exp (-S.a q)^2 * RawCircular.dot S.μ f g q := by
      rw [spatialHorizontalDot_eq,he]
    _ = Real.exp (-S.a q)^2 * RawCircular.dot S.μ f g q *
        (Real.sin (θ q)^2+Real.cos (θ q)^2) := by rw [Real.sin_sq_add_cos_sq,mul_one]
    _ = _ := by
      simp only [frameD,lapseTangent,lapseNormal,tangentFrame,normalFrame,RawCircular.dot]
      norm_num
      field_simp [S.μ_pos.ne']
      linear_combination -(orbD 0 f q*orbD 0 g q+S.μ^2*orbD 1 f q*orbD 1 g q) *
        Real.sin_sq_add_cos_sq (θ q)

private theorem lapseHorizontal_trace_frame (S : Space) {θ f : OrbitPlane→ℝ} {q : OrbitPlane}
    (hθ : DifferentiableAt ℝ θ q) (hf : ContDiffAt ℝ 2 f q) :
    spatialHorizontalTrace S f q =
      (∑ i : OrbitSlot, ∑ j : OrbitSlot,
        lapseNormal S θ q i * horizHess S f i j q * lapseNormal S θ q j) +
      frameD (lapseTangent S θ) (frameD (lapseTangent S θ) f) q +
        lapseMeridianCurvature S θ q * frameD (lapseNormal S θ) f q := by
  rw [lapseNormal_hess S hθ hf,spatialHorizontalTrace_eq]
  have U := frame_trace S.μ (S.a_smooth.differentiable (by simp) q) hθ hf
  have he : (Real.exp (2*S.a q))⁻¹=Real.exp (-2*S.a q) := by
    rw [←Real.exp_neg];congr 1;ring
  rw [he]
  change Real.exp (-2*S.a q)*conformalLaplacian S.μ f q = _
  unfold lapseMeridianCurvature
  dsimp only at U
  linear_combination -U

/-- Exact restriction of the ambient spatial lapse Laplacian to the leaf. -/
theorem lapseNormal_restriction (S : Space) {θ : OrbitPlane→ℝ} {q : OrbitPlane}
    (hp : q∈Exterior) (hθ : DifferentiableAt ℝ θ q) :
    S.U q * spatialLapseRatio S q = lapseSurfaceLap S θ S.U q +
      (∑ i : OrbitSlot, ∑ j : OrbitSlot,
        lapseNormal S θ q i*horizHess S S.U i j q*lapseNormal S θ q j) +
      lapseMeanCurvature S θ q * frameD (lapseNormal S θ) S.U q := by
  rw [spatialLapseRatio,lapseHorizontal_trace_frame S hθ
    ((U_smooth S).contDiffAt.of_le (by simp)),lapseHorizontal_dot_frame]
  unfold lapseSurfaceLap lapseMeanCurvature lapseAngularCurvature
  field_simp [(U_pos S hp).ne',(V_pos S hp).ne']
  ring

theorem lapseNormal_substatic_eq (S : Space) (W : GlobalTwist S) {q : OrbitPlane} (hq : q∈Exterior)
    (θ : OrbitPlane→ℝ) :
    lapseNormalSubstatic S θ q =
      2*(∑ i:OrbitSlot,spatialTwistB S W q i*lapseNormal S θ q i)^2 :=
  spatialSubstaticBase_quadratic S W hq (lapseNormal S θ q)

private theorem lapseNormal_substatic_relation (S : Space) (θ : OrbitPlane→ℝ) (q : OrbitPlane) :
    lapseNormalSubstatic S θ q=lapseNormalRicci S θ q -
      (∑ i:OrbitSlot,∑ j:OrbitSlot,
        lapseNormal S θ q i*horizHess S S.U i j q*lapseNormal S θ q j)/S.U q+
      spatialLapseRatio S q := by
  have E := lapseNormal_unit S θ q
  simp only [lapseNormalSubstatic,lapseNormalRicci,spatialSubstaticBase,Fin.sum_univ_two] at *
  by_cases h : S.U q=0
  · simp [h]
    linear_combination (spatialLapseRatio S q)*E
  · field_simp [h]
    linear_combination (norm:=ring) (S.U q*spatialLapseRatio S q)*E

/-- The true Jacobi expression (5.3) and its nonminimal counterpart.
No positivity or stability assumption is used in deriving the identity. -/
theorem lapseNormal_jacobi (S : Space) {θ : OrbitPlane→ℝ} {q : OrbitPlane}
    (hp : q∈Exterior) (hθ : DifferentiableAt ℝ θ q) :
    -lapseSurfaceLap S θ S.U q -
      (lapseNormalRicci S θ q+lapseSecondFormSq S θ q)*S.U q =
    lapseMeanCurvature S θ q*frameD (lapseNormal S θ) S.U q -
      S.U q*(lapseSecondFormSq S θ q+lapseNormalSubstatic S θ q) := by
  have R : S.U q*lapseNormalSubstatic S θ q =
      S.U q*lapseNormalRicci S θ q -
      (∑ i:OrbitSlot,∑ j:OrbitSlot,
        lapseNormal S θ q i*horizHess S S.U i j q*lapseNormal S θ q j)+
      S.U q*spatialLapseRatio S q := by
    rw [lapseNormal_substatic_relation]
    field_simp [(U_pos S hp).ne']
  have E := lapseNormal_restriction S hp hθ
  linear_combination (norm:=ring) R+E

private theorem lapseAngular_rate (S : Space) {θ : OrbitPlane→ℝ} {q : OrbitPlane}
    (hp : q∈Exterior) (hθ : DifferentiableAt ℝ θ q) :
    frameD (lapseNormal S θ) (lapseAngularCurvature S θ) q =
      frameD (lapseNormal S θ) (frameD (lapseNormal S θ) S.V) q/S.V q-
        (lapseAngularCurvature S θ q)^2 := by
  let N := lapseNormal S θ
  let v := frameD N S.V
  have dN (i:OrbitSlot) := (frame_component_differentiable S.μ
    (S.a_smooth.differentiable (by simp) q) hθ i).2
  have dV (i:OrbitSlot):DifferentiableAt ℝ (orbitD i S.V) q :=
    (directional_contDiffAt (n:=1) (planarBasis i) ((V_smooth S).contDiffAt.of_le (by simp))).differentiableAt (by simp)
  have dv : DifferentiableAt ℝ v q := ((dN 0).mul (dV 0)).add ((dN 1).mul (dV 1))
  have Vd := (V_smooth S).differentiable (by simp) q
  have V0 := (V_pos S hp).ne'
  have d (i:OrbitSlot):orbitD i (lapseAngularCurvature S θ) q =
      orbitD i v q/S.V q-v q*orbitD i S.V q/(S.V q)^2 := by
    change directional (planarBasis i) (fun p=>v p/S.V p) q=_
    rw [show (fun p=>v p/S.V p)=(fun p=>v p*(S.V p)⁻¹) by funext p; rw [div_eq_mul_inv]]
    have vi : DifferentiableAt ℝ (fun p=>(S.V p)⁻¹) q :=
      (hasDerivAt_inv V0).differentiableAt.comp q Vd
    rw [directional_mul_real _ dv vi,dir_chain (v:=planarBasis i) Vd (hasDerivAt_inv V0)]
    field_simp [V0]
    simp only [directional,orbitD]
    ring
  simp only [frameD,d,lapseAngularCurvature]
  dsimp only [v,N]
  field_simp [V0]
  simp only [frameD]
  ring

/-- The actual first variation of mean curvature, computed in the moving
normal field satisfying the native optical turning identity. -/
theorem lapseNormal_mean_rate (S : Space) {θ : OrbitPlane→ℝ} {q : OrbitPlane}
    (hq : q∈Exterior) (hθ : ContDiffAt ℝ 2 θ q)
    (turn : (fun p=>frameD (lapseNormal S θ) θ p+frameD (lapseTangent S θ) S.a p)
      =ᶠ[𝓝 q] frameD (lapseTangent S θ) (fun p=>Real.log (S.U p))) :
    S.U q * frameD (lapseNormal S θ) (lapseMeanCurvature S θ) q =
      -lapseSurfaceLap S θ S.U q -
      (lapseNormalRicci S θ q+lapseSecondFormSq S θ q)*S.U q := by
  let N:=lapseNormal S θ
  let T:=lapseTangent S θ
  let l:=fun p=>Real.log (S.U p)
  let κ:=lapseMeridianCurvature S θ
  have a2 : ContDiffAt ℝ 2 S.a q := S.a_smooth.contDiffAt.of_le (by simp)
  have du : ContDiffAt ℝ 2 S.U q := (U_smooth S).contDiffAt.of_le (by simp)
  have dv : ContDiffAt ℝ 2 S.V q := (V_smooth S).contDiffAt.of_le (by simp)
  have ul := (U_pos S hq)
  have vl := (V_pos S hq)
  have e:=wavefront_curvature_evolution S.μ a2 hθ turn
  have el:=Tlog_square S.μ (a2.differentiableAt (by simp)) (hθ.differentiableAt (by simp)) du ul
  change frameD N κ q-κ q*frameD N l q =
    Real.exp (-2*S.a q)*conformalLaplacian S.μ S.a q-
      (frameD T (frameD T l) q+(frameD T l q)^2+κ q*frameD N l q)-(κ q)^2 at e
  change frameD T (frameD T S.U) q/S.U q=frameD T (frameD T l) q+(frameD T l q)^2 at el
  have eκ : frameD N κ q=Real.exp (-2*S.a q)*conformalLaplacian S.μ S.a q-
      frameD T (frameD T S.U) q/S.U q-(κ q)^2 := by linarith only [e,el]
  have nd (i:OrbitSlot) := (frame_component_differentiable S.μ
    (a2.differentiableAt (by simp)) (hθ.differentiableAt (by simp)) i).2
  have td (i:OrbitSlot) := (frame_component_differentiable S.μ
    (a2.differentiableAt (by simp)) (hθ.differentiableAt (by simp)) i).1
  have ad (i:OrbitSlot):DifferentiableAt ℝ (orbitD i S.a) q :=
    (directional_contDiffAt (n:=1) (planarBasis i) a2).differentiableAt (by simp)
  have thd (i:OrbitSlot):DifferentiableAt ℝ (orbitD i θ) q :=
    (directional_contDiffAt (n:=1) (planarBasis i) hθ).differentiableAt (by simp)
  have curv : DifferentiableAt ℝ κ q :=
    (((nd 0).mul (ad 0)).add ((nd 1).mul (ad 1))).sub
      (((td 0).mul (thd 0)).add ((td 1).mul (thd 1)))
  have vd (i:OrbitSlot):DifferentiableAt ℝ (orbitD i S.V) q :=
    (directional_contDiffAt (n:=1) (planarBasis i) dv).differentiableAt (by simp)
  have nv : DifferentiableAt ℝ (frameD N S.V) q := ((nd 0).mul (vd 0)).add ((nd 1).mul (vd 1))
  have ang : DifferentiableAt ℝ (lapseAngularCurvature S θ) q := by
    have vi : DifferentiableAt ℝ (fun x=> (S.V x)⁻¹) q :=
      (hasDerivAt_inv vl.ne').differentiableAt.comp q (dv.differentiableAt (by simp))
    change DifferentiableAt ℝ (fun x=>frameD N S.V x / S.V x) q
    simp only [div_eq_mul_inv]
    exact nv.mul vi
  have hsplit : frameD N (lapseMeanCurvature S θ) q =
    frameD N κ q+frameD N (lapseAngularCurvature S θ) q := by
    have D(i:OrbitSlot):orbitD i (lapseMeanCurvature S θ) q =
      orbitD i κ q+orbitD i (lapseAngularCurvature S θ) q :=
      directional_add_real _ curv ang
    simp only [frameD,D]
    ring
  rw [hsplit,eκ,lapseAngular_rate S hq (hθ.differentiableAt (by simp))]
  have hR : lapseNormalRicci S θ q =
      -Real.exp (-2*S.a q)*conformalLaplacian S.μ S.a q-
      (∑ i:OrbitSlot,∑ j:OrbitSlot,
        N q i*horizHess S S.V i j q*N q j)/S.V q := by
    have E:=lapseNormal_baseRic S θ q
    simp only [lapseNormalRicci,spatialBaseRicci,Fin.sum_univ_two] at E ⊢
    dsimp only [N]
    field_simp [vl.ne']
    linear_combination (norm:=ring) (S.V q)*E
  rw [hR,lapseNormal_hess S (hθ.differentiableAt (by simp)) dv]
  have turn' := turn.self_of_nhds
  change frameD N θ q+frameD T S.a q=frameD T l q at turn'
  have logT : frameD T l q=frameD T S.U q/S.U q := frameD_log T (du.differentiableAt (by simp)) ul
  rw [turn',logT]
  unfold lapseSurfaceLap lapseSecondFormSq lapseAngularCurvature
  dsimp only [κ,N,T]
  field_simp [ul.ne',vl.ne']
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
