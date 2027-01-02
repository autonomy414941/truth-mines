/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedSpatialSubstatic
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalFocusing
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRetainedDiskScaling
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalFocusing
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalMovingFrame
import Mathlib.Tactic

/-! # Physical lapse expansion of the translated spatial fields

The actual physical substatic coefficients of the smooth translated
limit suffice for the normal derivative of the lapse expansion.
Use the original conformal moving frame and the actual two-jet
transport between Euclidean and product coordinates. No finite
rectangle spacetime package, boundary division or normal family is
assumed here. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "Plane" => (ℝ × ℝ)

/-- Meridional and circular principal curvatures of the actual
rotational surface, with the orientation of the physical frame. -/
def infiniteLapseMeridianCurvature (a θ:Plane→ℝ)(q:Plane):ℝ:=
  frameD (normalFrame 1 a θ) a q-frameD (tangentFrame 1 a θ) θ q

def infiniteLapseAngularCurvature (a v θ:Plane→ℝ)(q:Plane):ℝ:=
  frameD (normalFrame 1 a θ) v q/v q

def infiniteLapseMeanCurvature (a v θ:Plane→ℝ)(q:Plane):ℝ:=
  infiniteLapseMeridianCurvature a θ q+infiniteLapseAngularCurvature a v θ q

def infiniteLapseTwistNormal (a v y θ:Plane→ℝ)(q:Plane):ℝ:=
  ∑i:OrbitSlot,normalFrame 1 a θ q i*(orbitD i y q/(2*(v q)^2))

private def infiniteLapseHessNN (a f θ:Plane→ℝ)(q:Plane):ℝ:=
  ∑i:OrbitSlot,∑j:OrbitSlot,
    normalFrame 1 a θ q i*orbitHess (conformalBase 1 a) f i j q*
      normalFrame 1 a θ q j

private theorem packed_second_partial {O:Set E₂}(Oo:IsOpen O)
    {f:E₂→ℝ}(hf:ContDiffOn ℝ ∞ f O){q:Plane}(hq:microscopicEuclidean q∈O)
    (i j:OrbitSlot):
    orbitD i (orbitD j (f∘microscopicEuclidean)) q=
      partialDeriv i (partialDeriv j f) (microscopicEuclidean q) := by
  have P:orbitD j (f∘microscopicEuclidean)=ᶠ[𝓝 q] partialDeriv j f∘microscopicEuclidean:=by
    filter_upwards [(Oo.preimage microscopicEuclidean_smooth.continuous).mem_nhds hq] with p hp
    exact retainedPacked_orbD_at ((hf.contDiffAt (Oo.mem_nhds hp)).differentiableAt (by simp)) j
  have H:DifferentiableAt ℝ (partialDeriv j f) (microscopicEuclidean q):=
    (((hf.contDiffAt (Oo.mem_nhds hq)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  change directional (planarBasis i) _ q=_
  rw [directional_congr _ P]
  exact retainedPacked_orbD_at H i

private theorem physicalSubstaticHess_packed {O:Set E₂}(Oo:IsOpen O)
    {σ f:E₂→ℝ}(hσ:ContDiffOn ℝ ∞ σ O)(hf:ContDiffOn ℝ ∞ f O)
    {q:Plane}(hq:microscopicEuclidean q∈O)(i j:OrbitSlot):
    physicalSubstaticHess σ f (microscopicEuclidean q) i j=
      orbitHess (conformalBase 1 (σ∘microscopicEuclidean)) (f∘microscopicEuclidean) i j q := by
  have hs:= (hσ.contDiffAt (Oo.mem_nhds hq)).differentiableAt (by simp)
  have hfs:= (hf.contDiffAt (Oo.mem_nhds hq)).differentiableAt (by simp)
  have hΓ(k:OrbitSlot):
      horizontalΓ (conformalBase 1 (σ∘microscopicEuclidean)) q k i j=
        physicalSubstaticGamma σ (microscopicEuclidean q) k i j := by
    rw [horizontal_conformal_symbol (by norm_num) (hs.comp q
      (microscopicEuclidean_smooth.differentiable (by simp) q))]
    rw [show orbitD 0 (σ∘microscopicEuclidean) q=partialDeriv 0 σ (microscopicEuclidean q)
      from retainedPacked_orbD_at hs 0,
      show orbitD 1 (σ∘microscopicEuclidean) q=partialDeriv 1 σ (microscopicEuclidean q)
      from retainedPacked_orbD_at hs 1]
    rfl
  unfold physicalSubstaticHess orbitHess
  rw [packed_second_partial Oo hf hq]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [hΓ,show orbitD k (f∘microscopicEuclidean) q=
    partialDeriv k f (microscopicEuclidean q) from retainedPacked_orbD_at hfs k]

private theorem infiniteLapseHessNN_eq {a f θ:Plane→ℝ}{q:Plane}
    (ha:DifferentiableAt ℝ a q)(hθ:DifferentiableAt ℝ θ q)(hf:ContDiffAt ℝ 2 f q):
    infiniteLapseHessNN a f θ q =
      frameD (normalFrame 1 a θ) (frameD (normalFrame 1 a θ) f) q+
      (frameD (normalFrame 1 a θ) θ q+frameD (tangentFrame 1 a θ) a q)*
        frameD (tangentFrame 1 a θ) f q := by
  let N:=normalFrame 1 a θ
  have dN(i:OrbitSlot):=(frame_component_differentiable 1 ha hθ i).2
  have C0:=normal_frame_acceleration (μ:=1) (by norm_num) ha hθ 0
  have C1:=normal_frame_acceleration (μ:=1) (by norm_num) ha hθ 1
  dsimp only at C0 C1
  unfold infiniteLapseHessNN
  rw [moving_second (V:=N) (W:=N) dN hf]
  simp only [Fin.sum_univ_two,orbitHess] at *
  simp only [frameD] at C0 C1 ⊢
  dsimp only [N]
  linear_combination -C0*orbitD 0 f q-C1*orbitD 1 f q

private theorem infiniteLapseAngular_rate {a v θ:Plane→ℝ}{q:Plane}
    (ha:DifferentiableAt ℝ a q)(hθ:DifferentiableAt ℝ θ q)(hv:ContDiffAt ℝ 2 v q)
    (v0:0<v q):
    frameD (normalFrame 1 a θ) (infiniteLapseAngularCurvature a v θ) q=
      frameD (normalFrame 1 a θ) (frameD (normalFrame 1 a θ) v) q/v q-
        (infiniteLapseAngularCurvature a v θ q)^2 := by
  let N:=normalFrame 1 a θ
  let w:=frameD N v
  have dN(i:OrbitSlot):=(frame_component_differentiable 1 ha hθ i).2
  have dV(i:OrbitSlot):DifferentiableAt ℝ (orbitD i v) q:=
    (directional_contDiffAt (n:=1) (planarBasis i) hv).differentiableAt (by simp)
  have dw:DifferentiableAt ℝ w q:=((dN 0).mul (dV 0)).add ((dN 1).mul (dV 1))
  have Vd:=hv.differentiableAt (by norm_num)
  have d(i:OrbitSlot):orbitD i (infiniteLapseAngularCurvature a v θ) q=
      orbitD i w q/v q-w q*orbitD i v q/(v q)^2:=by
    change directional (planarBasis i) (fun p=>w p/v p) q=_
    rw [show (fun p=>w p/v p)=(fun p=>w p*(v p)⁻¹) by funext p;rw [div_eq_mul_inv]]
    have vi:DifferentiableAt ℝ (fun p=>(v p)⁻¹) q:=
      (hasDerivAt_inv v0.ne').differentiableAt.comp q Vd
    rw [directional_mul_real _ dw vi,dir_chain (v:=planarBasis i) Vd (hasDerivAt_inv v0.ne')]
    field_simp [v0.ne']
    simp only [directional,orbitD]
    ring
  simp only [frameD,d,infiniteLapseAngularCurvature]
  dsimp only [w,N]
  field_simp [v0.ne']
  simp only [frameD]
  ring

private theorem infiniteLapse_frame_norm (a θ:Plane→ℝ)(q:Plane):
    (normalFrame 1 a θ q 0)^2+(normalFrame 1 a θ q 1)^2=Real.exp (-2*a q) := by
  rw [show Real.exp (-2*a q)=Real.exp (-a q)^2 by
    rw [←Real.exp_nat_mul];congr 1;push_cast;ring]
  norm_num [normalFrame]
  linear_combination (Real.exp (-a q))^2*Real.sin_sq_add_cos_sq (θ q)

private theorem infiniteLapse_frame_dot (a θ u v:Plane→ℝ)(q:Plane):
    Real.exp (-2*a q)*(orbitD 0 u q*orbitD 0 v q+orbitD 1 u q*orbitD 1 v q)=
      frameD (tangentFrame 1 a θ) u q*frameD (tangentFrame 1 a θ) v q+
      frameD (normalFrame 1 a θ) u q*frameD (normalFrame 1 a θ) v q := by
  rw [show Real.exp (-2*a q)=Real.exp (-a q)^2 by
    rw [←Real.exp_nat_mul];congr 1;push_cast;ring]
  norm_num [frameD,tangentFrame,normalFrame]
  linear_combination -(Real.exp (-a q))^2*(orbitD 0 u q*orbitD 0 v q+orbitD 1 u q*orbitD 1 v q)*
    Real.sin_sq_add_cos_sq (θ q)

private theorem infiniteLapse_substatic_contraction {O:Set E₂}(Oo:IsOpen O)
    {σ U V Y:E₂→ℝ}(hσ:ContDiffOn ℝ ∞ σ O)(hU:ContDiffOn ℝ ∞ U O)
    (hV:ContDiffOn ℝ ∞ V O)(hY:ContDiffOn ℝ ∞ Y O)
    {q:Plane}(hq:microscopicEuclidean q∈O)(hs:physicalSubstaticSystemAt σ U V Y (microscopicEuclidean q))
    (θ:Plane→ℝ):
    let a:=σ∘microscopicEuclidean
    let u:=U∘microscopicEuclidean
    let v:=V∘microscopicEuclidean
    let y:=Y∘microscopicEuclidean
    2*(infiniteLapseTwistNormal a v y θ q)^2=
      -Real.exp (-2*a q)*conformalLaplacian 1 a q-
        infiniteLapseHessNN a v θ q/v q-infiniteLapseHessNN a u θ q/u q+
        Real.exp (-2*a q)*conformalLaplacian 1 u q/u q+
        (frameD (tangentFrame 1 a θ) u q*frameD (tangentFrame 1 a θ) v q+
          frameD (normalFrame 1 a θ) u q*frameD (normalFrame 1 a θ) v q)/(u q*v q) := by
  dsimp only
  let p:=microscopicEuclidean q
  let a:=σ∘microscopicEuclidean
  let u:=U∘microscopicEuclidean
  let v:=V∘microscopicEuclidean
  let y:=Y∘microscopicEuclidean
  let N:=normalFrame 1 a θ
  have B(i:OrbitSlot):physicalSubstaticTwistB V Y p i=orbitD i y q/(2*(v q)^2):=by
    unfold physicalSubstaticTwistB
    rw [show orbitD i y q=partialDeriv i Y p from
      retainedPacked_orbD_at ((hY.contDiffAt (Oo.mem_nhds hq)).differentiableAt (by simp)) i]
    rfl
  have L:physicalSubstaticLapseRatio σ U V p=
      Real.exp (-2*a q)*conformalLaplacian 1 u q/u q+
        (frameD (tangentFrame 1 a θ) u q*frameD (tangentFrame 1 a θ) v q+
          frameD N u q*frameD N v q)/(u q*v q):=by
    have dU(i:OrbitSlot):partialDeriv i U p=orbitD i u q:=
      (retainedPacked_orbD_at ((hU.contDiffAt (Oo.mem_nhds hq)).differentiableAt (by simp)) i).symm
    have dV(i:OrbitSlot):partialDeriv i V p=orbitD i v q:=
      (retainedPacked_orbD_at ((hV.contDiffAt (Oo.mem_nhds hq)).differentiableAt (by simp)) i).symm
    unfold physicalSubstaticLapseRatio physicalSubstaticTrace physicalSubstaticDot physicalGradientDot
    rw [←retainedPacked_laplacianOn Oo hU hq]
    simp only [Fin.sum_univ_two,dU,dV]
    rw [←infiniteLapse_frame_dot a θ u v q]
    change conformalLaplacian 1 u q/Real.exp (2*a q)/u q+
      ((orbitD 0 u q*orbitD 0 v q+orbitD 1 u q*orbitD 1 v q)/Real.exp (2*a q))/(u q*v q)=_
    rw [show Real.exp (-2*a q)=(Real.exp (2*a q))⁻¹ by rw [←Real.exp_neg];congr 1;ring]
    ring
  have Q:∑i:OrbitSlot,∑j:OrbitSlot,N q i*physicalSubstaticBase σ U V p i j*N q j=
      2*(infiniteLapseTwistNormal a v y θ q)^2:=by
    have E(i j:OrbitSlot):physicalSubstaticBase σ U V p i j=
        2*physicalSubstaticTwistB V Y p i*physicalSubstaticTwistB V Y p j:=hs.1 i j
    simp only [E,B,Fin.sum_univ_two,infiniteLapseTwistNormal,N]
    ring
  have R:∑i:OrbitSlot,∑j:OrbitSlot,N q i*physicalSubstaticRicci σ p i j*N q j=
      -Real.exp (-2*a q)*conformalLaplacian 1 a q:=by
    have hLap:Δ σ p=conformalLaplacian 1 a q:=(retainedPacked_laplacianOn Oo hσ hq).symm
    calc _= -((N q 0)^2+(N q 1)^2)*conformalLaplacian 1 a q:=by
          simp [Fin.sum_univ_two,physicalSubstaticRicci,hLap]
          ring
      _ = _ := by rw [show (N q 0)^2+(N q 1)^2=Real.exp (-2*a q)
          from infiniteLapse_frame_norm a θ q]
  have M:∑i:OrbitSlot,∑j:OrbitSlot,N q i*physicalSubstaticMetric σ p i j*N q j=1:=by
    simp [Fin.sum_univ_two,physicalSubstaticMetric,show σ p=a q from rfl]
    have h:=infiniteLapse_frame_norm a θ q
    have E:Real.exp (2*a q)*Real.exp (-2*a q)=1:=by
      rw [←Real.exp_add,show 2*a q+-2*a q=0 by ring,Real.exp_zero]
    linear_combination Real.exp (2*a q)*h+E
  have H(f:E₂→ℝ)(hf:ContDiffOn ℝ ∞ f O):
      (∑i:OrbitSlot,∑j:OrbitSlot,N q i*physicalSubstaticHess σ f p i j*N q j)=
      infiniteLapseHessNN a (f∘microscopicEuclidean) θ q:=by
    have E(i j:OrbitSlot):physicalSubstaticHess σ f p i j=
      orbitHess (conformalBase 1 a) (f∘microscopicEuclidean) i j q:=
      physicalSubstaticHess_packed Oo hσ hf hq i j
    simp only [E,infiniteLapseHessNN,N]
  calc 2*(infiniteLapseTwistNormal a v y θ q)^2 = _ := Q.symm
    _ = (∑i:OrbitSlot,∑j:OrbitSlot,N q i*physicalSubstaticRicci σ p i j*N q j)-
      (∑i:OrbitSlot,∑j:OrbitSlot,N q i*physicalSubstaticHess σ V p i j*N q j)/v q-
      (∑i:OrbitSlot,∑j:OrbitSlot,N q i*physicalSubstaticHess σ U p i j*N q j)/u q+
      physicalSubstaticLapseRatio σ U V p*
        (∑i:OrbitSlot,∑j:OrbitSlot,N q i*physicalSubstaticMetric σ p i j*N q j):=by
      simp only [physicalSubstaticBase,Fin.sum_univ_two]
      dsimp [v,u,p]
      ring
    _ = _ := by rw [R,H V hV,H U hU,L,M,mul_one];ring

/-- The true lapse-normal expansion rate from the physical substatic
base tensor and the actual optical turning relation. The conclusion
is strictly local, at a point with positive lapse and axial radius. -/
theorem infiniteLapse_frame_expansion_rate {O:Set E₂}(Oo:IsOpen O)
    {σ U V Y:E₂→ℝ}(hσ:ContDiffOn ℝ ∞ σ O)(hU:ContDiffOn ℝ ∞ U O)
    (hV:ContDiffOn ℝ ∞ V O)(hY:ContDiffOn ℝ ∞ Y O)
    {q:Plane}(hq:microscopicEuclidean q∈O)
    (U0:0<U (microscopicEuclidean q))(V0:0<V (microscopicEuclidean q))
    (hs:physicalSubstaticSystemAt σ U V Y (microscopicEuclidean q))
    {θ:Plane→ℝ}(hθ:ContDiffAt ℝ 2 θ q)
    (turn:let a:=σ∘microscopicEuclidean
      let u:=U∘microscopicEuclidean
      (fun p=>frameD (normalFrame 1 a θ) θ p+frameD (tangentFrame 1 a θ) a p)
        =ᶠ[𝓝 q] frameD (tangentFrame 1 a θ) (fun p=>Real.log (u p))) :
    let a:=σ∘microscopicEuclidean
    let u:=U∘microscopicEuclidean
    let v:=V∘microscopicEuclidean
    let y:=Y∘microscopicEuclidean
    let N:=normalFrame 1 a θ
    let H:=infiniteLapseMeanCurvature a v θ
    frameD N H q-H q*frameD N u q/u q=
      -(infiniteLapseMeridianCurvature a θ q)^2-
      (infiniteLapseAngularCurvature a v θ q)^2-
      2*(infiniteLapseTwistNormal a v y θ q)^2 := by
  dsimp only
  let a:=σ∘microscopicEuclidean
  let u:=U∘microscopicEuclidean
  let v:=V∘microscopicEuclidean
  let y:=Y∘microscopicEuclidean
  let N:=normalFrame 1 a θ
  let T:=tangentFrame 1 a θ
  let κ:=infiniteLapseMeridianCurvature a θ
  let wcurv:=infiniteLapseAngularCurvature a v θ
  let l:=fun p=>Real.log (u p)
  have ha:ContDiffAt ℝ 2 a q:=
    ((hσ.contDiffAt (Oo.mem_nhds hq)).comp q microscopicEuclidean_smooth.contDiffAt).of_le (by simp)
  have hu:ContDiffAt ℝ 2 u q:=
    ((hU.contDiffAt (Oo.mem_nhds hq)).comp q microscopicEuclidean_smooth.contDiffAt).of_le (by simp)
  have hv:ContDiffAt ℝ 2 v q:=
    ((hV.contDiffAt (Oo.mem_nhds hq)).comp q microscopicEuclidean_smooth.contDiffAt).of_le (by simp)
  have u0:0<u q:=U0
  have v0:0<v q:=V0
  have ad:=ha.differentiableAt (by norm_num)
  have td:=hθ.differentiableAt (by norm_num)
  have logT:frameD T l q=frameD T u q/u q:=frameD_log T (hu.differentiableAt (by norm_num)) u0
  have turn':frameD N θ q+frameD T a q=frameD T u q/u q:=turn.self_of_nhds.trans logT
  have e:=wavefront_curvature_evolution 1 ha hθ turn
  have el:=Tlog_square 1 ad td hu u0
  change frameD N κ q-κ q*frameD N l q=
    Real.exp (-2*a q)*conformalLaplacian 1 a q-
      (frameD T (frameD T l) q+(frameD T l q)^2+κ q*frameD N l q)-(κ q)^2 at e
  change frameD T (frameD T u) q/u q=frameD T (frameD T l) q+(frameD T l q)^2 at el
  have eκ:frameD N κ q=Real.exp (-2*a q)*conformalLaplacian 1 a q-
      frameD T (frameD T u) q/u q-(κ q)^2:=by linarith only [e,el]
  have ewcurv:frameD N wcurv q=infiniteLapseHessNN a v θ q/v q-
      (frameD T u q*frameD T v q)/(u q*v q)-(wcurv q)^2:=by
    have h:=infiniteLapseHessNN_eq ad td hv
    change infiniteLapseHessNN a v θ q=frameD N (frameD N v) q+
      (frameD N θ q+frameD T a q)*frameD T v q at h
    rw [turn'] at h
    rw [infiniteLapseAngular_rate ad td hv v0,h]
    field_simp [u0.ne',v0.ne']
    ring
  have trace:Real.exp (-2*a q)*conformalLaplacian 1 u q=
      infiniteLapseHessNN a u θ q+frameD T (frameD T u) q+κ q*frameD N u q:=by
    have h:=frame_trace 1 ad td hu
    have hN:=infiniteLapseHessNN_eq ad td hu
    dsimp only at h
    change frameD N (frameD N u) q+frameD T (frameD T u) q=
      Real.exp (-2*a q)*conformalLaplacian 1 u q-
        (frameD N θ q+frameD T a q)*frameD T u q+
        (frameD T θ q-frameD N a q)*frameD N u q at h
    change infiniteLapseHessNN a u θ q=frameD N (frameD N u) q+
      (frameD N θ q+frameD T a q)*frameD T u q at hN
    dsimp [κ,infiniteLapseMeridianCurvature]
    linear_combination -h-hN
  have dN(i:OrbitSlot):=(frame_component_differentiable 1 ad td i).2
  have dT(i:OrbitSlot):=(frame_component_differentiable 1 ad td i).1
  have da(i:OrbitSlot):DifferentiableAt ℝ (orbitD i a) q:=
    (directional_contDiffAt (n:=1) (planarBasis i) ha).differentiableAt (by simp)
  have dθ(i:OrbitSlot):DifferentiableAt ℝ (orbitD i θ) q:=
    (directional_contDiffAt (n:=1) (planarBasis i) hθ).differentiableAt (by simp)
  have dκ:DifferentiableAt ℝ κ q:=
    (((dN 0).mul (da 0)).add ((dN 1).mul (da 1))).sub
      (((dT 0).mul (dθ 0)).add ((dT 1).mul (dθ 1)))
  have dV(i:OrbitSlot):DifferentiableAt ℝ (orbitD i v) q:=
    (directional_contDiffAt (n:=1) (planarBasis i) hv).differentiableAt (by simp)
  have dw:DifferentiableAt ℝ (frameD N v) q:=((dN 0).mul (dV 0)).add ((dN 1).mul (dV 1))
  have dwcurv:DifferentiableAt ℝ wcurv q:=by
    change DifferentiableAt ℝ (fun p=>frameD N v p/v p) q
    simp only [div_eq_mul_inv]
    exact dw.mul ((hasDerivAt_inv v0.ne').differentiableAt.comp q (hv.differentiableAt (by norm_num)))
  have hsplit:frameD N (infiniteLapseMeanCurvature a v θ) q=
      frameD N κ q+frameD N wcurv q:=by
    have D(i:OrbitSlot):orbitD i (infiniteLapseMeanCurvature a v θ) q=
      orbitD i κ q+orbitD i wcurv q:=directional_add_real _ dκ dwcurv
    simp only [frameD,D]
    ring
  have substatic:=infiniteLapse_substatic_contraction Oo hσ hU hV hY hq hs θ
  change 2*(infiniteLapseTwistNormal a v y θ q)^2=
      -Real.exp (-2*a q)*conformalLaplacian 1 a q-
        infiniteLapseHessNN a v θ q/v q-infiniteLapseHessNN a u θ q/u q+
        Real.exp (-2*a q)*conformalLaplacian 1 u q/u q+
        (frameD T u q*frameD T v q+frameD N u q*frameD N v q)/(u q*v q) at substatic
  rw [trace] at substatic
  change frameD N (infiniteLapseMeanCurvature a v θ) q-
    (κ q+wcurv q)*frameD N u q/u q=-(κ q)^2-(wcurv q)^2-
    2*(infiniteLapseTwistNormal a v y θ q)^2
  rw [hsplit,eκ,ewcurv]
  have wEq:wcurv q=frameD N v q/v q:=rfl
  rw [wEq] at *
  linear_combination (norm:= (field_simp [u0.ne',v0.ne'];ring)) substatic

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
