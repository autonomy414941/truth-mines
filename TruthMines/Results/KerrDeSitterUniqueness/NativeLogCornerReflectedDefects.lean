/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedMeasure
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenIdentity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerIndividualWindows
import Mathlib.Tactic

/-! # Actual reflected gradient differences

The coercive estimates for W minus Sigma and w minus Sigma hold
also on the regular reflected patches. This follows from the existing
actual exterior inequalities, parity and continuity. The normalized
differences are identified with genuine Euclidean gradient vectors. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem logCornerAxisDefect_reflect (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 B:ℝ):
    logCornerAxisDefect S T left north r0 B∘cornerThetaReflect 0=
      logCornerAxisDefect S T left north r0 B:=by
  funext z
  exact congrArg₂ (fun x y:ℝ=>x-y)
    (congrFun (logCornerW_reflect_axis S T left north r0 (axisSquareEta B)) z)
    (congrFun (logCornerSigma_reflect_axis S left north r0) z)

theorem logCornerHorizonDefect_reflect (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ):
    logCornerHorizonDefect S T left north r0∘cornerThetaReflect (Real.pi/2)=
      logCornerHorizonDefect S T left north r0:=by
  funext z
  exact congrArg₂ (fun x y:ℝ=>x-y)
    (congrFun (logCornerw_reflect_horizon S T left north r0) z)
    (congrFun (logCornerSigma_reflect_horizon S left north r0) z)

theorem logCornerAxisDefect_reflected_smoothAt (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 B:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi){z:OrbitPlane}
    (ht:0≤z.1)(hθ:z.2∈Ioo (-(Real.pi/2)) (Real.pi/2)):
    ContDiffAt ℝ ∞ (logCornerAxisDefect S T left north r0 B) z:=
  (logCornerW_reflected_smoothAt S T left north hr hrx hry (axisSquareEta B) ht hθ).sub
    (logCornerSigma_smooth_reflected S left north hr).contDiffAt

theorem logCornerHorizonDefect_reflected_smoothAt (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi){z:OrbitPlane}
    (ht:0≤z.1)(hθ:z.2∈Ioo 0 Real.pi):
    ContDiffAt ℝ ∞ (logCornerHorizonDefect S T left north r0) z:=
  (logCornerw_reflected_smoothAt S T left north hr hrx hry ht hθ).sub
    (logCornerSigma_smooth_reflected S left north hr).contDiffAt

private theorem cornerGradient_continuousAt {f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f z):
    ContinuousAt (fun v=>conformalDot 1 f f v) z:=by
  have h0:ContinuousAt (orbD 0 f) z:=(orbD_smoothAt' hf 0).continuousAt
  have h1:ContinuousAt (orbD 1 f) z:=(orbD_smoothAt' hf 1).continuousAt
  exact (continuousAt_const.mul (h0.mul h0)).add (h1.mul h1)

private theorem corner_defect_edge_bound {f W:OrbitPlane→ℝ}{C t θ:ℝ}
    (hθ:θ∈Icc 0 (Real.pi/2))(hf:ContDiffAt ℝ ∞ f (t,θ))(hW:ContDiffAt ℝ ∞ W (t,θ))
    (h:∀s∈Ioo 0 (Real.pi/2),conformalDot 1 f f (t,s)≤C*(-conformalLaplacian 1 W (t,s))):
    conformalDot 1 f f (t,θ)≤C*(-conformalLaplacian 1 W (t,θ)):=by
  have H:θ∈closure (Ioo 0 (Real.pi/2)):=by
    rw [closure_Ioo (ne_of_lt (half_pos Real.pi_pos))]
    exact hθ
  let :NeBot (𝓝[Ioo 0 (Real.pi/2)] θ):=mem_closure_iff_nhdsWithin_neBot.mp H
  have hF:ContinuousAt (fun s:ℝ=>conformalDot 1 f f (t,s)) θ:=
    (cornerGradient_continuousAt hf).comp (continuous_const.prodMk continuous_id).continuousAt
  have hG:ContinuousAt (fun s:ℝ=>C*(-conformalLaplacian 1 W (t,s))) θ:=
    (continuousAt_const.mul (conformalLaplacian_continuousAt' 1 hW).neg).comp
      (continuous_const.prodMk continuous_id).continuousAt
  exact le_of_tendsto_of_tendsto hF.continuousWithinAt hG.continuousWithinAt
    (eventually_mem_nhdsWithin.mono h)

private theorem corner_defect_bound_reflect {f W:OrbitPlane→ℝ}{e C:ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f (cornerThetaReflect e z))
    (hW:ContDiffAt ℝ ∞ W (cornerThetaReflect e z))
    (hfE:f∘cornerThetaReflect e=f)(hWE:W∘cornerThetaReflect e=W)
    (h:conformalDot 1 f f (cornerThetaReflect e z)≤
      C*(-conformalLaplacian 1 W (cornerThetaReflect e z))):
    conformalDot 1 f f z≤C*(-conformalLaplacian 1 W z):=by
  have Hf:=cornerThetaReflect_dot e (hf.differentiableAt (by simp))
  have HW:=cornerThetaReflect_laplacian e hW
  rw [hfE] at Hf
  rw [hWE] at HW
  rwa [Hf,HW]

theorem logCorner_axis_reflected_defect_bound (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 B:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(hB:0≤B)
    (hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B)
    {z:OrbitPlane}(ht:0≤z.1)(hθ:z.2∈Ioo (-(Real.pi/2)) (Real.pi/2)):
    conformalDot 1 (logCornerAxisDefect S T left north r0 B)
      (logCornerAxisDefect S T left north r0 B) z≤axisDefectConstant B*
        (-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z):=by
  rcases z with ⟨t,θ⟩
  let f:=logCornerAxisDefect S T left north r0 B
  let W:=logCornerW S T left north r0 (axisSquareEta B)
  have hi(s:ℝ)(hs:s∈Ioo 0 (Real.pi/2)):
      conformalDot 1 f f (t,s)≤axisDefectConstant B*(-conformalLaplacian 1 W (t,s)):=
    logCorner_gradient_defect_bound S T left north hB hr
      (logCornerMap_interior S.μ_pos hr hrx hry left north (z:=(t,s)) ht hs)
      (hb _ (logCornerMap_mem_collar S left north hr hrx hry (z:=(t,s)) ht hs))
  have hp(s:ℝ)(hs:0≤s)(hs':s<Real.pi/2):
      conformalDot 1 f f (t,s)≤axisDefectConstant B*(-conformalLaplacian 1 W (t,s)):=by
    have H:s∈Ioo (-(Real.pi/2)) (Real.pi/2):=⟨by linarith [Real.pi_pos],hs'⟩
    exact corner_defect_edge_bound ⟨hs,hs'.le⟩
      (logCornerAxisDefect_reflected_smoothAt S T left north hr hrx hry (z:=(t,s)) ht H)
      (logCornerW_reflected_smoothAt S T left north hr hrx hry _ (z:=(t,s)) ht H) hi
  by_cases h:0≤θ
  · exact hp θ h hθ.2
  · have hs:0≤2*0-θ:=by linarith
    have hs':2*0-θ<Real.pi/2:=by linarith [hθ.1]
    have H: (cornerThetaReflect 0 (t,θ)).2∈Ioo (-(Real.pi/2)) (Real.pi/2):=
      ⟨by change -(Real.pi/2)<2*0-θ;linarith [Real.pi_pos],hs'⟩
    exact corner_defect_bound_reflect
      (logCornerAxisDefect_reflected_smoothAt S T left north hr hrx hry ht H)
      (logCornerW_reflected_smoothAt S T left north hr hrx hry _ ht H)
      (logCornerAxisDefect_reflect S T left north r0 B)
      (logCornerW_reflect_axis S T left north r0 _) (hp _ hs hs')

theorem logCorner_horizon_reflected_defect_bound (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    {z:OrbitPlane}(ht:0≤z.1)(hθ:z.2∈Ioo 0 Real.pi):
    conformalDot 1 (logCornerHorizonDefect S T left north r0)
        (logCornerHorizonDefect S T left north r0) z≤
      -conformalLaplacian 1 (logCornerw S T left north r0) z:=by
  rcases z with ⟨t,θ⟩
  let f:=logCornerHorizonDefect S T left north r0
  let W:=logCornerw S T left north r0
  have hi(s:ℝ)(hs:s∈Ioo 0 (Real.pi/2)):
      conformalDot 1 f f (t,s)≤1*(-conformalLaplacian 1 W (t,s)):=by
    simpa only [one_mul] using logCorner_horizon_gradient_defect_bound S T left north hr
      (logCornerMap_interior S.μ_pos hr hrx hry left north (z:=(t,s)) ht hs)
  have hp(s:ℝ)(hs:0<s)(hs':s≤Real.pi/2):
      conformalDot 1 f f (t,s)≤1*(-conformalLaplacian 1 W (t,s)):=by
    have H:s∈Ioo 0 Real.pi:=⟨hs,by linarith [Real.pi_pos]⟩
    exact corner_defect_edge_bound ⟨hs.le,hs'⟩
      (logCornerHorizonDefect_reflected_smoothAt S T left north hr hrx hry (z:=(t,s)) ht H)
      (logCornerw_reflected_smoothAt S T left north hr hrx hry (z:=(t,s)) ht H) hi
  by_cases h:θ≤Real.pi/2
  · simpa only [one_mul] using hp θ hθ.1 h
  · have hs:0<2*(Real.pi/2)-θ:=by linarith [hθ.2]
    have hs':2*(Real.pi/2)-θ≤Real.pi/2:=by linarith
    have H:(cornerThetaReflect (Real.pi/2) (t,θ)).2∈Ioo 0 Real.pi:=
      ⟨hs,by change 2*(Real.pi/2)-θ<Real.pi;linarith [hθ.1]⟩
    simpa only [one_mul] using corner_defect_bound_reflect
      (logCornerHorizonDefect_reflected_smoothAt S T left north hr hrx hry (z:=cornerThetaReflect (Real.pi/2) (t,θ)) ht H)
      (logCornerw_reflected_smoothAt S T left north hr hrx hry (z:=cornerThetaReflect (Real.pi/2) (t,θ)) ht H)
      (logCornerHorizonDefect_reflect S T left north r0)
      (logCornerw_reflect_horizon S T left north r0) (hp _ hs hs')

theorem cornerNormalizedPull_planarGradient_sq (M t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (cornerShiftEquiv t z)):
    ‖LocalDisk.planarGradient (cornerNormalizedPull M t f) z‖^2=
      conformalDot 1 f f (cornerShiftEquiv t z)/M^2:=by
  rw [←cornerNormalizedPull_gradSq M t hf,EuclideanSpace.norm_sq_eq]
  unfold gradSq
  apply Finset.sum_congr rfl
  intro i _
  simp [LocalDisk.planarGradient,Real.norm_eq_abs,sq_abs]

theorem cornerNormalizedPull_planarGradient_norm {M:ℝ}(hM:0<M)(t:ℝ)
    {f:OrbitPlane→ℝ}{z:E₂}(hf:DifferentiableAt ℝ f (cornerShiftEquiv t z)):
    ‖LocalDisk.planarGradient (cornerNormalizedPull M t f) z‖=
      Real.sqrt (conformalDot 1 f f (cornerShiftEquiv t z))/M:=by
  rw [←Real.sqrt_sq (norm_nonneg _),cornerNormalizedPull_planarGradient_sq M t hf,
    Real.sqrt_div (conformalGradientEnergy_nonneg 1 f _),Real.sqrt_sq hM.le]

theorem cornerNormalizedPull_gradient_difference (M t:ℝ){f g:OrbitPlane→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f (cornerShiftEquiv t z))(hg:ContDiffAt ℝ ∞ g (cornerShiftEquiv t z)):
    LocalDisk.planarGradient (cornerNormalizedPull M t f) z-
      LocalDisk.planarGradient (cornerNormalizedPull M t g) z=
        LocalDisk.planarGradient (cornerNormalizedPull M t (fun p=>f p-g p)) z:=by
  have H:cornerNormalizedPull M t (fun p=>f p-g p)=
      fun w=>cornerNormalizedPull M t f w-cornerNormalizedPull M t g w:=by
    funext w
    unfold cornerNormalizedPull
    ring
  ext i
  simp only [LocalDisk.planarGradient,PiLp.sub_apply,WithLp.ofLp_toLp]
  unfold partialDeriv
  rw [H]
  change _=fderiv ℝ (cornerNormalizedPull M t f-cornerNormalizedPull M t g) z (stdBasis i)
  rw [fderiv_sub ((cornerNormalizedPull_smoothAt M t hf).differentiableAt (by simp))
    ((cornerNormalizedPull_smoothAt M t hg).differentiableAt (by simp)),ContinuousLinearMap.sub_apply]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
