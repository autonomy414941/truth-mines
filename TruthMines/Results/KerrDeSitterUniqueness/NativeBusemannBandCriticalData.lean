/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannHorizonFrameLimit
import Mathlib.Tactic

/-! # Regularity of the actual critical-frame data on the angular band

The positive axial radius, rather than the vanishing lapse, controls
smoothness of the true target map and its frame. The density drift
is excluded from this smooth family and is handled separately by
its genuine one-sided limit. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

theorem ef2Band_HyperbolicMap_positive (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi):nativeHyperbolicMap S T p∈targetPositive:=by
  change 0<targetVector (nativeTargetX S p) (T.Y p) 0
  rw [targetVector_zero]
  exact sq_pos_of_pos (ef2Band_V_pos S hp)

theorem ef2Band_TargetPotential_C2 (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi):ContDiffAt ℝ 2 (ef2NativeTargetPotential S T) (nativeHyperbolicMap S T p):=
  ((targetPotential_smoothOn _ _).contDiffAt
    (targetPositive_open.mem_nhds (ef2Band_HyperbolicMap_positive S T hp))).of_le (by simp)

theorem ef2Band_Potential_C2 (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi):ContDiffAt ℝ 2 (ef2NativePotential S T) p:=
  (ef2Band_TargetPotential_C2 S T hp).comp p ((nativeHyperbolicMap_smooth S T).contDiffAt.of_le (by simp))

theorem ef2Band_OrbitUnit_C2 (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi)(i:Fin 2):
    ContDiffAt ℝ 2 (fun q=>ef2OrbitUnit S.μ (nativeAreaFields S T).k q i) p:=
  (((ef2Band_K_C3 S T hp).of_le (by norm_num)).neg.exp).mul contDiffAt_const

theorem ef2Band_rotation_C2 (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi)(i:Fin 2):
    ContDiffAt ℝ 2 (fun q=>rotationComponent (nativeAreaFields S T) q i) p:=
  (directional_contDiffAt (n:=2) (planarBasis i) (T.smooth.contDiffAt.of_le (by simp))).div
    (((V_smooth S).contDiffAt.of_le (by simp)).pow 2) (pow_ne_zero _ (ef2Band_V_pos S hp).ne')

theorem ef2Band_Diff_C2 (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi)(a i:Fin 2):
    ContDiffAt ℝ 2 (fun q=>ef2ActualDiff S.μ (nativeAreaFields S T) q a i) p:=by
  fin_cases a
  · change ContDiffAt ℝ 2 (fun q=>2*ef2OrbitUnit S.μ (nativeAreaFields S T).k q i*
      orbitD i (logRadius (nativeAreaFields S T)) q) p
    exact (contDiffAt_const.mul (ef2Band_OrbitUnit_C2 S T hp i)).mul
      (directional_contDiffAt (n:=2) (planarBasis i) (ef2Band_logRadius_C3 S T hp))
  · change ContDiffAt ℝ 2 (fun q=>ef2OrbitUnit S.μ (nativeAreaFields S T).k q i*
      rotationComponent (nativeAreaFields S T) q i) p
    exact (ef2Band_OrbitUnit_C2 S T hp i).mul (ef2Band_rotation_C2 S T hp i)

theorem ef2Band_Energy_C2 (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi):ContDiffAt ℝ 2 (ef2ActualEnergy S.μ (nativeAreaFields S T)) p:=by
  have C:ContDiffAt ℝ 2 (fun q=>∑ a:Fin 2,∑ i:Fin 2,(ef2ActualDiff S.μ (nativeAreaFields S T) q a i)^2) p:=by
    apply ContDiffAt.sum
    intro a _
    apply ContDiffAt.sum
    intro i _
    exact (ef2Band_Diff_C2 S T hp a i).pow 2
  apply C.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually (lt_mem_nhds hp.1),
    continuous_snd.continuousAt.tendsto.eventually (gt_mem_nhds hp.2)] with q ql qr
  exact (ef2ActualDiff_norm S.μ (nativeAreaFields S T)
    ((V_smooth S).differentiable (by simp) q) (ef2Band_V_pos S ⟨ql,qr⟩)).symm

private theorem orbitHess_band_continuousAt (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi){f:OrbitPlane→ℝ}(hf:ContDiffAt ℝ 3 f p)(i j:Fin 2):
    ContinuousAt (fun q=>orbitHess (conformalBase S.μ (nativeAreaFields S T).k) f i j q) p:=by
  let k:=(nativeAreaFields S T).k
  have hk:ContDiffAt ℝ 3 k p:=ef2Band_K_C3 S T hp
  have D {g:OrbitPlane→ℝ}(hg:ContDiffAt ℝ 3 g p)(a:Fin 2):
      ContDiffAt ℝ 2 (orbitD a g) p:=directional_contDiffAt (n:=2) (planarBasis a) hg
  have DD:ContinuousAt (orbitD i (orbitD j f)) p:=
    (directional_contDiffAt (n:=1) (planarBasis i) (D hf j)).continuousAt
  have C:ContinuousAt (fun q=>orbitD i (orbitD j f) q-
      orbitD i k q*orbitD j f q-orbitD j k q*orbitD i f q+
      flatBaseEntry S.μ i j*conformalDot S.μ k f q) p:=
    ((DD.sub ((D hk i).continuousAt.mul (D hf j).continuousAt)).sub
      ((D hk j).continuousAt.mul (D hf i).continuousAt)).add
      (continuousAt_const.mul (cd_dot S.μ (n:=2) hk hf).continuousAt)
  apply C.congr_of_eventuallyEq
  filter_upwards [hk.eventually (by norm_num)] with q hq
  exact conformal_orbitHess S.μ_pos.ne' (hq.differentiableAt (by norm_num)) f i j

theorem ef2Band_Hessian_continuousAt (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi)(a i j:Fin 2):
    ContinuousAt (fun q=>ef2ActualHessian S.μ (nativeAreaFields S T) q a i j) p:=by
  let F:=nativeAreaFields S T
  have hw:=ef2Band_logRadius_C3 S T hp
  have hY:ContDiffAt ℝ 3 F.twist p:=T.smooth.contDiffAt.of_le (by simp)
  have B:ContinuousAt (fun q=>ef2OrbitUnit S.μ F.k q i*ef2OrbitUnit S.μ F.k q j) p:=
    (ef2Band_OrbitUnit_C2 S T hp i).continuousAt.mul (ef2Band_OrbitUnit_C2 S T hp j).continuousAt
  fin_cases a
  · change ContinuousAt (fun q=>ef2OrbitUnit S.μ F.k q i*ef2OrbitUnit S.μ F.k q j*
      (2*orbitHess (conformalBase S.μ F.k) (logRadius F) i j q+
        rotationComponent F q i*rotationComponent F q j)) p
    exact B.mul ((continuousAt_const.mul (orbitHess_band_continuousAt S T hp hw i j)).add
      ((ef2Band_rotation_C2 S T hp i).continuousAt.mul (ef2Band_rotation_C2 S T hp j).continuousAt))
  · have dC {f:OrbitPlane→ℝ}(hf:ContDiffAt ℝ 3 f p)(i:Fin 2):ContinuousAt (orbitD i f) p:=
      (directional_contDiffAt (n:=2) (planarBasis i) hf).continuousAt
    change ContinuousAt (fun q=>ef2OrbitUnit S.μ F.k q i*ef2OrbitUnit S.μ F.k q j*
      ((orbitHess (conformalBase S.μ F.k) F.twist i j q-
        2*(orbitD i (logRadius F) q*orbitD j F.twist q+orbitD j (logRadius F) q*orbitD i F.twist q))/(F.axial q)^2)) p
    exact B.mul (((orbitHess_band_continuousAt S T hp hY i j).sub
      (continuousAt_const.mul (((dC hw i).mul (dC hY j)).add ((dC hw j).mul (dC hY i))))).div
      ((V_smooth S).continuous.continuousAt.pow 2) (pow_ne_zero _ (ef2Band_V_pos S hp).ne'))

theorem ef2Band_N_continuousAt (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi)(a:Fin 2):
    ContinuousAt (fun q=>ef2NativeN S T q a) p:=by
  let M:=nativeHyperbolicMap S T
  have hm:ContinuousAt M p:=(nativeHyperbolicMap_smooth S T).continuous.continuousAt
  have C:ContinuousAt (fun z=>ef2TargetFrameGradient (ef2NativeTargetPotential S T) z a) (M p):=by
    unfold ef2TargetFrameGradient partialDeriv
    have hD:ContDiffAt ℝ 1 (fun z:Plane=>fderiv ℝ (ef2NativeTargetPotential S T) z (stdBasis a)) (M p):=
      ((ef2Band_TargetPotential_C2 S T hp).fderiv_right_succ).clm_apply contDiffAt_const
    exact (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.continuousAt.mul hD.continuousAt
  exact C.comp hm

theorem ef2Band_N_norm_lt (S:Space)(T:GlobalTwist S)(hJ:T.J≠0){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi):∑ a,(ef2NativeN S T p a)^2<1:=by
  have hz:0<nativeHyperbolicMap S T p 0:=ef2Band_HyperbolicMap_positive S T hp
  have hcd:relativeAxisTwistValue T true≠relativeAxisTwistValue T false:=by
    simp [relativeAxisTwistValue,relativeAxisSign]
    intro h
    exact hJ (by linarith)
  unfold ef2NativeN ef2NativeTargetPotential
  rw [ef2TargetFrameGradient_norm _ hz]
  exact targetPotential_gradient_lt_one _ _ hcd hz

theorem ef2Band_Energy_pos_of_F (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi)(hF:0<nativeBusemannF S T p):
    0<ef2ActualEnergy S.μ (nativeAreaFields S T) p:=by
  rw [nativeBusemannF_eq_raw S T hp] at hF
  have hW:0<targetWeightSum (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)
    (nativeHyperbolicMap S T p):=targetWeightSum_pos _ _ (ef2Band_HyperbolicMap_positive S T hp)
  change 0<ef2ActualEnergy S.μ (nativeAreaFields S T) p*
    (targetWeightSum (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)
      (nativeHyperbolicMap S T p))⁻¹^4 at hF
  exact pos_of_mul_pos_left hF (pow_nonneg (inv_nonneg.mpr hW.le) _)

theorem ef2Band_LogF_germ (S:Space)(T:GlobalTwist S){p:OrbitPlane}
    (hp:p.2∈Ioo 0 Real.pi)(hE:0<ef2ActualEnergy S.μ (nativeAreaFields S T) p):
    Real.log∘nativeBusemannF S T=ᶠ[𝓝 p]
      fun q=>2*ef2NativePotential S T q+Real.log (ef2ActualEnergy S.μ (nativeAreaFields S T) q):=by
  let F:=nativeAreaFields S T
  let E:=ef2ActualEnergy S.μ F
  have hEc:ContinuousAt E p:=(ef2Band_Energy_C2 S T hp).continuousAt
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually (lt_mem_nhds hp.1),
    continuous_snd.continuousAt.tendsto.eventually (gt_mem_nhds hp.2),
    hEc.tendsto.eventually (lt_mem_nhds hE)] with q ql qr he
  have hq:q.2∈Ioo 0 Real.pi:=⟨ql,qr⟩
  have hW:0<targetWeightSum (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)
    (nativeHyperbolicMap S T q):=targetWeightSum_pos _ _ (ef2Band_HyperbolicMap_positive S T hq)
  rw [Function.comp_apply,nativeBusemannF_eq_raw S T hq]
  unfold nativeBusemannRawF ef2NativePotential ef2NativeTargetPotential targetPotential
  change Real.log (E q*(targetWeightSum _ _ _)⁻¹^4)=_
  rw [Real.log_mul he.ne' (pow_ne_zero _ (inv_ne_zero hW.ne')),Real.log_pow,Real.log_inv]
  change _=2*(-2*Real.log (targetWeightSum _ _ _))+Real.log (E q)
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
