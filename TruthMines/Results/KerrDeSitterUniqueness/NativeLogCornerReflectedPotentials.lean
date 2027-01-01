/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerIndividualWindows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerEdges
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerIndividualWindows
import Mathlib.Tactic

/-! # Genuine smooth reflected scalar patches on a logarithmic corner

The axis square potential is reflected through the axis; the horizon
square potential is reflected through the horizon. The two patches use
the same globally smooth conformal field. Superharmonicity follows from
the actual exterior equations, reflection of the flat Laplacian, and
continuity at the regular edge. No normalized mass bound is assumed. -/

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
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerThetaReflect (e:ℝ)(z:OrbitPlane):OrbitPlane:=(z.1,2*e-z.2)

private def cornerThetaReflectD : OrbitPlane→L[ℝ]OrbitPlane:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem cornerThetaReflect_smooth (e:ℝ):ContDiff ℝ ∞ (cornerThetaReflect e):=
  contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

private theorem cornerThetaReflect_deriv (e:ℝ)(z:OrbitPlane):
    HasFDerivAt (cornerThetaReflect e) cornerThetaReflectD z:=by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
    ((hasFDerivAt_const (2*e) z).sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  convert h using 1 <;> simp [cornerThetaReflectD,cornerThetaReflect]

private def cornerReflectSign (i:Fin 2):ℝ:=if i=0 then 1 else -1

private theorem cornerReflect_basis (i:Fin 2):
    cornerThetaReflectD (planarBasis i)=cornerReflectSign i • planarBasis i:=by
  fin_cases i <;> ext <;> norm_num [cornerThetaReflectD,cornerReflectSign,planarBasis]

private theorem cornerReflect_partial (e:ℝ){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f (cornerThetaReflect e z))(i:Fin 2):
    orbD i (f∘cornerThetaReflect e) z=cornerReflectSign i*orbD i f (cornerThetaReflect e z):=by
  unfold orbD
  rw [(hf.hasFDerivAt.comp z (cornerThetaReflect_deriv e z)).fderiv,
    ContinuousLinearMap.comp_apply,cornerReflect_basis,map_smul,smul_eq_mul]

theorem cornerThetaReflect_laplacian (e:ℝ){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f (cornerThetaReflect e z)):
    conformalLaplacian 1 (f∘cornerThetaReflect e) z=
      conformalLaplacian 1 f (cornerThetaReflect e z):=by
  let R:=cornerThetaReflect e
  have he:∀ᶠ v in 𝓝 z,DifferentiableAt ℝ f (R v):=
    (cornerThetaReflect_smooth e).continuous.continuousAt.tendsto.eventually
      (((hf.of_le (by simp:(1:ℕ∞ω)≤∞)).eventually (by norm_num)).mono
        fun _ h=>h.differentiableAt (by norm_num))
  have H(i:Fin 2):orbD i (orbD i (f∘R)) z=orbD i (orbD i f) (R z):=by
    have E:orbD i (f∘R)=ᶠ[𝓝 z] fun v=>cornerReflectSign i*(orbD i f∘R) v:=by
      filter_upwards [he] with v hv
      exact cornerReflect_partial e hv i
    have hdi:ContDiffAt ℝ ∞ (orbD i f) (R z):=
      (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have EE:orbD i (orbD i (f∘R)) z=orbD i (fun v=>cornerReflectSign i*(orbD i f∘R) v) z:=
      directional_congr _ E
    rw [EE,orbD_scale_local i (cornerReflectSign i)
      ((hdi.comp z (cornerThetaReflect_smooth e).contDiffAt).differentiableAt (by simp)),
      cornerReflect_partial e (hdi.differentiableAt (by simp))]
    fin_cases i <;> simp [cornerReflectSign,R]
  change 1⁻¹^2*orbD 0 (orbD 0 (f∘R)) z+orbD 1 (orbD 1 (f∘R)) z=
    1⁻¹^2*orbD 0 (orbD 0 f) (R z)+orbD 1 (orbD 1 f) (R z)
  rw [H 0,H 1]

private theorem corner_map_reflect_axis (μ r0:ℝ)(left north:Bool)(z:OrbitPlane):
    logCornerMap μ left north r0 (cornerThetaReflect 0 z)=
      ((logCornerMap μ left north r0 z).1,
       2*logCornerSide north-(logCornerMap μ left north r0 z).2):=by
  rcases z with ⟨t,θ⟩
  have h:cornerThetaReflect 0 (t,θ)=(t,-θ):=by
    ext <;> simp [cornerThetaReflect]
  rw [h]
  simp only [logCornerMap,logCornerX,logCornerY,logCornerRadius,Real.cos_neg,Real.sin_neg]
  congr 1; ring

private theorem corner_map_reflect_horizon (μ r0:ℝ)(left north:Bool)(z:OrbitPlane):
    logCornerMap μ left north r0 (cornerThetaReflect (Real.pi/2) z)=
      (2*logCornerSide left-(logCornerMap μ left north r0 z).1,
       (logCornerMap μ left north r0 z).2):=by
  rcases z with ⟨t,θ⟩
  have h:2*(Real.pi/2)=Real.pi:=by ring
  simp only [cornerThetaReflect,h,logCornerMap,logCornerX,logCornerY,logCornerRadius,
    Real.cos_pi_sub,Real.sin_pi_sub]
  congr 1; ring

theorem logCornerW_reflect_axis (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 η:ℝ):
    logCornerW S T left north r0 η∘cornerThetaReflect 0=logCornerW S T left north r0 η:=by
  funext z
  unfold Function.comp logCornerW
  rw [corner_map_reflect_axis]
  have H:=nativeAxisSquarePotential_even S T north η
    (logCornerMap S.μ left north r0 z).1 (logCornerMap S.μ left north r0 z).2
  cases north
  · rw [show logCornerSide false=Real.pi from rfl,H.2]
    rfl
  · rw [show logCornerSide true=0 from rfl,mul_zero,zero_sub,H.1]
    rfl

theorem logCornerw_reflect_horizon (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ):
    logCornerw S T left north r0∘cornerThetaReflect (Real.pi/2)=logCornerw S T left north r0:=by
  funext z
  unfold Function.comp logCornerw
  rw [corner_map_reflect_horizon]
  have H:=nativeHorizonSquarePotential_even S T
    (logCornerMap S.μ left north r0 z).1 (logCornerMap S.μ left north r0 z).2
  cases left
  · rw [show logCornerSide false=Real.pi from rfl,H.2]
    rfl
  · rw [show logCornerSide true=0 from rfl,mul_zero,zero_sub,H.1]
    rfl

theorem logCornerSigma_reflect_axis (S:Space)(left north:Bool)(r0:ℝ):
    logCornerSigma S left north r0∘cornerThetaReflect 0=logCornerSigma S left north r0:=by
  funext z
  unfold Function.comp logCornerSigma
  rw [corner_map_reflect_axis]
  have H:=S.a_reflected (logCornerMap S.μ left north r0 z).1 (logCornerMap S.μ left north r0 z).2
  cases north
  · rw [show logCornerSide false=Real.pi from rfl,H.2.2.2]
    rfl
  · rw [show logCornerSide true=0 from rfl,mul_zero,zero_sub,H.2.2.1]
    rfl

theorem logCornerSigma_reflect_horizon (S:Space)(left north:Bool)(r0:ℝ):
    logCornerSigma S left north r0∘cornerThetaReflect (Real.pi/2)=logCornerSigma S left north r0:=by
  funext z
  unfold Function.comp logCornerSigma
  rw [corner_map_reflect_horizon]
  have H:=S.a_reflected (logCornerMap S.μ left north r0 z).1 (logCornerMap S.μ left north r0 z).2
  cases left
  · rw [show logCornerSide false=Real.pi from rfl,H.2.1]
    rfl
  · rw [show logCornerSide true=0 from rfl,mul_zero,zero_sub,H.1]
    rfl

theorem logCornerSigma_smooth_reflected (S:Space)(left north:Bool){r0:ℝ}(hr:0<r0):
    ContDiff ℝ ∞ (logCornerSigma S left north r0):=
  (S.a_smooth.comp (logCornerMap_smooth _ _ _ _)).add (logCorner_logRadius_smooth hr)

private theorem logCornerW_smooth_nonnegative (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 η:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi){t θ:ℝ}
    (ht:0≤t)(hθ:0≤θ)(hθ':θ<Real.pi/2):
    ContDiffAt ℝ ∞ (logCornerW S T left north r0 η) (t,θ):=by
  rcases hθ.eq_or_lt with h|h
  · subst θ
    exact (logCorner_axis_trace S T left north hr hrx η ht).1
  · exact logCornerW_smoothAt_interior S T left north hr η
      (logCornerMap_interior S.μ_pos hr hrx hry left north ht ⟨h,hθ'⟩)

private theorem logCornerw_smooth_lower (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi){t θ:ℝ}
    (ht:0≤t)(hθ:0<θ)(hθ':θ≤Real.pi/2):
    ContDiffAt ℝ ∞ (logCornerw S T left north r0) (t,θ):=by
  rcases hθ'.eq_or_lt with h|h
  · subst θ
    exact (logCorner_horizon_trace S T left north hr hry ht).1
  · exact logCornerw_smoothAt_interior S T left north hr
      (logCornerMap_interior S.μ_pos hr hrx hry left north ht ⟨hθ,h⟩)

theorem logCornerW_reflected_smoothAt (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(η:ℝ){z:OrbitPlane}
    (ht:0≤z.1)(hθ:z.2∈Ioo (-(Real.pi/2)) (Real.pi/2)):
    ContDiffAt ℝ ∞ (logCornerW S T left north r0 η) z:=by
  rcases z with ⟨t,θ⟩
  by_cases h:0≤θ
  · exact logCornerW_smooth_nonnegative S T left north hr hrx hry ht h hθ.2
  · have H:ContDiffAt ℝ ∞ (logCornerW S T left north r0 η) (cornerThetaReflect 0 (t,θ)):=by
      change ContDiffAt ℝ ∞ _ (t,2*0-θ)
      apply logCornerW_smooth_nonnegative S T left north hr hrx hry ht
      · linarith
      · linarith [hθ.1]
    rw [←logCornerW_reflect_axis S T left north r0 η]
    exact H.comp _ (cornerThetaReflect_smooth 0).contDiffAt

theorem logCornerw_reflected_smoothAt (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi){z:OrbitPlane}
    (ht:0≤z.1)(hθ:z.2∈Ioo 0 Real.pi):
    ContDiffAt ℝ ∞ (logCornerw S T left north r0) z:=by
  rcases z with ⟨t,θ⟩
  by_cases h:θ≤Real.pi/2
  · exact logCornerw_smooth_lower S T left north hr hrx hry ht hθ.1 h
  · have H:ContDiffAt ℝ ∞ (logCornerw S T left north r0)
        (cornerThetaReflect (Real.pi/2) (t,θ)):=by
      change ContDiffAt ℝ ∞ _ (t,2*(Real.pi/2)-θ)
      apply logCornerw_smooth_lower S T left north hr hrx hry ht
      · linarith [hθ.2]
      · linarith
    rw [←logCornerw_reflect_horizon S T left north r0]
    exact H.comp _ (cornerThetaReflect_smooth _).contDiffAt

private theorem corner_lap_edge_nonpos {f:OrbitPlane→ℝ}{t θ:ℝ}
    (hθ:θ∈Icc 0 (Real.pi/2))(hf:ContDiffAt ℝ ∞ f (t,θ))
    (h:∀s∈Ioo 0 (Real.pi/2),conformalLaplacian 1 f (t,s)≤0):
    conformalLaplacian 1 f (t,θ)≤0:=by
  have H:θ∈closure (Ioo 0 (Real.pi/2)):=by
    rw [closure_Ioo (ne_of_lt (half_pos Real.pi_pos))]
    exact hθ
  let :NeBot (𝓝[Ioo 0 (Real.pi/2)] θ):=mem_closure_iff_nhdsWithin_neBot.mp H
  have hc:ContinuousAt (fun s:ℝ=>conformalLaplacian 1 f (t,s)) θ:=
    (conformalLaplacian_continuousAt' 1 hf).comp (continuous_const.prodMk continuous_id).continuousAt
  exact le_of_tendsto hc.continuousWithinAt (eventually_mem_nhdsWithin.mono h)

theorem logCornerW_reflected_superharmonic (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 B:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(hB:0≤B)
    (hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B)
    {z:OrbitPlane}(ht:0≤z.1)(hθ:z.2∈Ioo (-(Real.pi/2)) (Real.pi/2)):
    conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z≤0:=by
  rcases z with ⟨t,θ⟩
  let W:=logCornerW S T left north r0 (axisSquareEta B)
  have hi(s:ℝ)(hs:s∈Ioo 0 (Real.pi/2)):conformalLaplacian 1 W (t,s)≤0:=by
    have he:=logCornerMap_interior S.μ_pos hr hrx hry left north (z:=(t,s)) ht hs
    have hbc:=hb _ (logCornerMap_mem_collar S left north hr hrx hry (z:=(t,s)) ht hs)
    have H:=(logCorner_coercivity S T left north r0 hB hr he hbc).1
    have hp:0≤targetPotential (actualTargetBackground S T) (logCornerMap S.μ left north r0 (t,s)):=by
      unfold targetPotential
      exact mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
    have hnon:0≤(logCornerRadius r0 (t,s))^2*(2*targetPotential (actualTargetBackground S T)
        (logCornerMap S.μ left north r0 (t,s))+
        (∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) (logCornerMap S.μ left north r0 (t,s)))^2)+
        (∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i (logCornerMap S.μ left north r0 (t,s)))^2)+
        (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) (logCornerMap S.μ left north r0 (t,s)))^2)):=by positivity
    have hn:0≤ -conformalLaplacian 1 W (t,s):=
      (mul_nonneg (div_nonneg (axisSquareEta_pos B).le (by norm_num)) hnon).trans H
    linarith
  have hp(s:ℝ)(hs:0≤s)(hs':s<Real.pi/2):conformalLaplacian 1 W (t,s)≤0:=
    corner_lap_edge_nonpos ⟨hs,hs'.le⟩
      (logCornerW_smooth_nonnegative S T left north hr hrx hry ht hs hs') hi
  by_cases h:0≤θ
  · exact hp θ h hθ.2
  · have hs:0≤2*0-θ:=by linarith
    have hs':2*0-θ<Real.pi/2:=by linarith [hθ.1]
    have hf:ContDiffAt ℝ ∞ W (cornerThetaReflect 0 (t,θ)):=
      logCornerW_smooth_nonnegative S T left north hr hrx hry ht hs hs'
    have H:=cornerThetaReflect_laplacian 0 hf
    rw [show W∘cornerThetaReflect 0=W from logCornerW_reflect_axis S T left north r0 _] at H
    rw [H]
    exact hp _ hs hs'

theorem logCornerw_reflected_superharmonic (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    {z:OrbitPlane}(ht:0≤z.1)(hθ:z.2∈Ioo 0 Real.pi):
    conformalLaplacian 1 (logCornerw S T left north r0) z≤0:=by
  rcases z with ⟨t,θ⟩
  let w:=logCornerw S T left north r0
  have hi(s:ℝ)(hs:s∈Ioo 0 (Real.pi/2)):conformalLaplacian 1 w (t,s)≤0:=by
    have H:=logCorner_horizonPotential_equation S T left north r0 hr
      (logCornerMap_interior S.μ_pos hr hrx hry left north (z:=(t,s)) ht hs)
    have hp:0≤targetPotential (actualTargetBackground S T) (logCornerMap S.μ left north r0 (t,s)):=by
      unfold targetPotential
      exact mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
    have hn:0≤ -conformalLaplacian 1 w (t,s):=by rw [H];positivity
    linarith
  have hp(s:ℝ)(hs:0<s)(hs':s≤Real.pi/2):conformalLaplacian 1 w (t,s)≤0:=
    corner_lap_edge_nonpos ⟨hs.le,hs'⟩ (logCornerw_smooth_lower S T left north hr hrx hry ht hs hs') hi
  by_cases h:θ≤Real.pi/2
  · exact hp θ hθ.1 h
  · have hs:0<2*(Real.pi/2)-θ:=by linarith [hθ.2]
    have hs':2*(Real.pi/2)-θ≤Real.pi/2:=by linarith
    have hf:ContDiffAt ℝ ∞ w (cornerThetaReflect (Real.pi/2) (t,θ)):=
      logCornerw_smooth_lower S T left north hr hrx hry ht hs hs'
    have H:=cornerThetaReflect_laplacian (Real.pi/2) hf
    rw [show w∘cornerThetaReflect (Real.pi/2)=w from logCornerw_reflect_horizon S T left north r0] at H
    rw [H]
    exact hp _ hs hs'

/-- The pointwise conformal Laplacian is the actual Euclidean one
under the canonical coordinate packing, including each regular edge. -/
theorem cornerPacked_laplacian {f:OrbitPlane→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f (euclideanPlane z)):
    Laplacian.laplacian (f∘euclideanPlane) z=conformalLaplacian 1 f (euclideanPlane z):=by
  have hs:ContDiffAt ℝ ∞ (f∘euclideanPlane) z:=hf.comp z euclideanPlane.contDiff.contDiffAt
  have H(i:Fin 2):partialDeriv i (partialDeriv i (f∘euclideanPlane)) z=
      orbD i (orbD i f) (euclideanPlane z):=by
    have E:partialDeriv i (f∘euclideanPlane)=ᶠ[𝓝 z] orbD i f∘euclideanPlane:=by
      filter_upwards [euclideanPlane.continuous.continuousAt.tendsto.eventually
        (((hf.of_le (by simp:(1:ℕ∞ω)≤∞)).eventually (by norm_num)).mono
          fun _ h=>h.differentiableAt (by norm_num))] with w hw
      exact plane_partial hw i
    have hdi:ContDiffAt ℝ ∞ (orbD i f) (euclideanPlane z):=
      (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    change fderiv ℝ (partialDeriv i (f∘euclideanPlane)) z (stdBasis i)=_
    rw [E.fderiv_eq]
    exact plane_partial (hdi.differentiableAt (by simp)) i
  rw [euclidean_laplacian_eq_partial_sum hs,Fin.sum_univ_two,H 0,H 1]
  change _=1⁻¹^2*orbD 0 (orbD 0 f) (euclideanPlane z)+orbD 1 (orbD 1 f) (euclideanPlane z)
  norm_num

theorem cornerPacked_gradient_norm {f:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (euclideanPlane z)):
    ‖fderiv ℝ (f∘euclideanPlane) z‖=Real.sqrt (conformalDot 1 f f (euclideanPlane z)):=by
  have h:=LocalDisk.gradientMagnitude_sq_eq_gradSq (f∘euclideanPlane) z
  change ‖fderiv ℝ (f∘euclideanPlane) z‖^2=gradSq (f∘euclideanPlane) z at h
  unfold gradSq at h
  rw [Fin.sum_univ_two,plane_partial hf 0,plane_partial hf 1] at h
  rw [←Real.sqrt_sq (norm_nonneg (fderiv ℝ (f∘euclideanPlane) z)),h]
  congr 1
  change _=1⁻¹^2*(orbD 0 f (euclideanPlane z)*orbD 0 f (euclideanPlane z))+
    orbD 1 f (euclideanPlane z)*orbD 1 f (euclideanPlane z)
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
