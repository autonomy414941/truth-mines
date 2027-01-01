/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedRegular
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials

/-! # Coercivity for the regular fields on the reflected corner discs

The sum of the actual density and regular-field Dirichlet integrand
is controlled by the superharmonic defect, including the open regular
edges. All comparisons use the native pullback metric.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem dot_sub_const (f : OrbitPlane→ℝ) (c : ℝ) (z : OrbitPlane) :
    conformalDot 1 (fun w=>f w-c) (fun w=>f w-c) z=conformalDot 1 f f z := by
  have H (i : Fin 2) : orbD i (fun w=>f w-c) z=orbD i f z := by
    unfold orbD
    rw [fderiv_sub_const]
  change (1:ℝ)⁻¹^2*(orbD 0 (fun w=>f w-c) z*orbD 0 (fun w=>f w-c) z)+
    orbD 1 (fun w=>f w-c) z*orbD 1 (fun w=>f w-c) z =
    (1:ℝ)⁻¹^2*(orbD 0 f z*orbD 0 f z)+orbD 1 f z*orbD 1 f z
  rw [H,H]

private theorem logCornerA_energy (S : Space) (left north : Bool) (r0 : ℝ) {z : OrbitPlane}
    (hz : logCornerMap S.μ left north r0 z∈Exterior) :
    conformalDot 1 (logCornerA S left north r0) (logCornerA S left north r0) z =
      (logCornerRadius r0 z)^2 * ∑ i:Fin 2,
        (d S.μ i (nativeAxisLogLapse S) (logCornerMap S.μ left north r0 z))^2 := by
  have ha : ContDiffAt ℝ ∞ (nativeAxisLogLapse S) (logCornerMap S.μ left north r0 z) :=
    (U_smooth S).contDiffAt.log (U_pos S hz).ne'
  unfold logCornerA
  rw [dot_sub_const]
  change conformalDot 1 (nativeAxisLogLapse S∘logCornerMap S.μ left north r0)
    (nativeAxisLogLapse S∘logCornerMap S.μ left north r0) z=_
  rw [logCornerPull_dot _ _ _ _ (ha.differentiableAt (by simp))
    (ha.differentiableAt (by simp))]
  simp [targetGradientDot,pow_two]

private theorem logCornerP_energy (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 : ℝ) {z : OrbitPlane} (hz : logCornerMap S.μ left north r0 z∈Exterior) :
    conformalDot 1 (logCornerP S T left north r0) (logCornerP S T left north r0) z =
      (logCornerRadius r0 z)^2 * ∑ i:Fin 2,
        (d S.μ i (actualTargetBackground S T).p (logCornerMap S.μ left north r0 z))^2 := by
  have hp : ContDiffAt ℝ ∞ (actualTargetBackground S T).p (logCornerMap S.μ left north r0 z) :=
    (nativeRegularFields S T).logAxial_smoothOn.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz)
  unfold logCornerP
  change conformalDot 1 ((actualTargetBackground S T).p∘logCornerMap S.μ left north r0)
    ((actualTargetBackground S T).p∘logCornerMap S.μ left north r0) z=_
  rw [logCornerPull_dot _ _ _ _ (hp.differentiableAt (by simp)) (hp.differentiableAt (by simp))]
  simp [targetGradientDot,pow_two]

private theorem axis_energy_interior (S : Space) (T : GlobalTwist S) (left north : Bool)
    {B r0 : ℝ} (hB : 0≤B) (hr : 0<r0) {z : OrbitPlane}
    (hz : logCornerMap S.μ left north r0 z∈Exterior)
    (hb : |logCornerB S T left north r0 z|≤B) :
    logCornerQ S left north r0 z+conformalDot 1 (logCornerA S left north r0)
      (logCornerA S left north r0) z ≤ (10/axisSquareEta B)*
      (-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z) := by
  have H := (logCorner_coercivity S T left north r0 hB hr hz hb).1
  have hη := axisSquareEta_pos B
  have HC := mul_le_mul_of_nonneg_left H (show 0≤10/axisSquareEta B by positivity)
  rw [← mul_assoc,show 10/axisSquareEta B*(axisSquareEta B/10)=1 by
    field_simp [hη.ne'],one_mul] at HC
  rw [logCornerQ_eq S T left north r0 hr,logCornerA_energy S left north r0 hz]
  let p := logCornerMap S.μ left north r0 z
  let A := actualTargetBackground S T
  have h1 : 0≤(∑ i:Fin 2,(targetB S.μ A i p)^2) := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h2 : 0≤(∑ i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2) :=
    Finset.sum_nonneg fun _ _=>sq_nonneg _
  have H1 := mul_nonneg (sq_nonneg (logCornerRadius r0 z)) h1
  have H2 := mul_nonneg (sq_nonneg (logCornerRadius r0 z)) h2
  dsimp only [p,A] at H1 H2
  nlinarith only [HC,H1,H2]

private theorem horizon_energy_interior (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 : ℝ} (hr : 0<r0) {z : OrbitPlane}
    (hz : logCornerMap S.μ left north r0 z∈Exterior) :
    logCornerQ S left north r0 z+conformalDot 1 (logCornerP S T left north r0)
      (logCornerP S T left north r0) z ≤ 2*
      (-conformalLaplacian 1 (logCornerw S T left north r0) z) := by
  rw [logCornerQ_eq S T left north r0 hr,logCornerP_energy S T left north r0 hz,
    logCorner_horizonPotential_equation S T left north r0 hr hz]
  let p := logCornerMap S.μ left north r0 z
  let A := actualTargetBackground S T
  have h1 : 0≤(∑ i:Fin 2,(d S.μ i A.p p)^2) := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h2 : 0≤(∑ i:Fin 2,(targetB S.μ A i p)^2) := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have H1 := mul_nonneg (sq_nonneg (logCornerRadius r0 z)) h1
  have H2 := mul_nonneg (sq_nonneg (logCornerRadius r0 z)) h2
  dsimp only [p,A] at H1 H2
  nlinarith only [H1,H2]

theorem logCornerQ_reflected_smooth (S : Space) (left north : Bool) {r0 : ℝ}
    (hr : 0<r0) : ContDiff ℝ ∞ (logCornerQ S left north r0) :=
  contDiff_const.mul ((contDiff_const.mul (logCornerSigma_smooth_reflected S left north hr)).exp)

private theorem logCornerQ_reflect {S : Space} {left north : Bool} {r0 e : ℝ}
    (h : logCornerSigma S left north r0∘cornerThetaReflect e=logCornerSigma S left north r0) :
    logCornerQ S left north r0∘cornerThetaReflect e=logCornerQ S left north r0 := by
  funext z
  unfold Function.comp logCornerQ
  have E := congrFun h z
  change logCornerSigma S left north r0 (cornerThetaReflect e z)=_ at E
  rw [E]

private theorem energy_continuousAt {a : OrbitPlane→ℝ} {z : OrbitPlane}
    (ha : ContDiffAt ℝ ∞ a z) :
    ContinuousAt (fun v=>conformalDot 1 a a v) z := by
  have h0 : ContinuousAt (orbD 0 a) z := (orbD_smoothAt' ha 0).continuousAt
  have h1 : ContinuousAt (orbD 1 a) z := (orbD_smoothAt' ha 1).continuousAt
  exact (continuousAt_const.mul (h0.mul h0)).add (h1.mul h1)

private theorem energy_edge {Q a W : OrbitPlane→ℝ} {C t θ : ℝ}
    (hθ : θ∈Icc 0 (Real.pi/2)) (hQ : ContinuousAt Q (t,θ))
    (ha : ContDiffAt ℝ ∞ a (t,θ)) (hW : ContDiffAt ℝ ∞ W (t,θ))
    (h : ∀s∈Ioo 0 (Real.pi/2), Q (t,s)+conformalDot 1 a a (t,s) ≤
      C*(-conformalLaplacian 1 W (t,s))) :
    Q (t,θ)+conformalDot 1 a a (t,θ)≤C*(-conformalLaplacian 1 W (t,θ)) := by
  have H : θ∈closure (Ioo 0 (Real.pi/2)) := by
    rw [closure_Ioo (ne_of_lt (half_pos Real.pi_pos))]
    exact hθ
  let : NeBot (𝓝[Ioo 0 (Real.pi/2)] θ) := mem_closure_iff_nhdsWithin_neBot.mp H
  have hF : ContinuousAt (fun s:ℝ=>Q (t,s)+conformalDot 1 a a (t,s)) θ :=
    (hQ.add (energy_continuousAt ha)).comp (continuous_const.prodMk continuous_id).continuousAt
  have hG : ContinuousAt (fun s:ℝ=>C*(-conformalLaplacian 1 W (t,s))) θ :=
    (continuousAt_const.mul (conformalLaplacian_continuousAt' 1 hW).neg).comp
      (continuous_const.prodMk continuous_id).continuousAt
  exact le_of_tendsto_of_tendsto hF.continuousWithinAt hG.continuousWithinAt
    (eventually_mem_nhdsWithin.mono h)

private theorem energy_reflect {Q a W : OrbitPlane→ℝ} {e C : ℝ} {z : OrbitPlane}
    (ha : ContDiffAt ℝ ∞ a (cornerThetaReflect e z))
    (hW : ContDiffAt ℝ ∞ W (cornerThetaReflect e z))
    (hQE : Q∘cornerThetaReflect e=Q) (haE : a∘cornerThetaReflect e=a)
    (hWE : W∘cornerThetaReflect e=W)
    (h : Q (cornerThetaReflect e z)+conformalDot 1 a a (cornerThetaReflect e z)≤
      C*(-conformalLaplacian 1 W (cornerThetaReflect e z))) :
    Q z+conformalDot 1 a a z≤C*(-conformalLaplacian 1 W z) := by
  have HA : conformalDot 1 (a∘cornerThetaReflect e) (a∘cornerThetaReflect e) z =
      conformalDot 1 a a (cornerThetaReflect e z) := by
    change (1:ℝ)⁻¹^2*(orbD 0 (a∘cornerThetaReflect e) z*orbD 0 (a∘cornerThetaReflect e) z)+
      orbD 1 (a∘cornerThetaReflect e) z*orbD 1 (a∘cornerThetaReflect e) z =
      (1:ℝ)⁻¹^2*(orbD 0 a (cornerThetaReflect e z)*orbD 0 a (cornerThetaReflect e z))+
      orbD 1 a (cornerThetaReflect e z)*orbD 1 a (cornerThetaReflect e z)
    rw [cornerReflect_partial e (ha.differentiableAt (by simp)) 0,
      cornerReflect_partial e (ha.differentiableAt (by simp)) 1]
    norm_num [cornerReflectSign]
  have HW := cornerThetaReflect_laplacian e hW
  rw [haE] at HA
  rw [hWE] at HW
  have HQ := congrFun hQE z
  change Q (cornerThetaReflect e z)=Q z at HQ
  rw [HA,HW,←HQ]
  exact h

theorem logCorner_axis_retained_energy (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 B : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi) (hB : 0≤B)
    (hb : ∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B)
    {z : OrbitPlane} (ht : 0≤z.1) (hθ : z.2∈Ioo (-(Real.pi/2)) (Real.pi/2)) :
    logCornerQ S left north r0 z+conformalDot 1 (logCornerA S left north r0)
      (logCornerA S left north r0) z≤(10/axisSquareEta B)*
      (-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z) := by
  rcases z with ⟨t,θ⟩
  let Q := logCornerQ S left north r0
  let a := logCornerA S left north r0
  let W := logCornerW S T left north r0 (axisSquareEta B)
  have hi(s:ℝ)(hs:s∈Ioo 0 (Real.pi/2)) :
      Q (t,s)+conformalDot 1 a a (t,s)≤(10/axisSquareEta B)*(-conformalLaplacian 1 W (t,s)) :=
    axis_energy_interior S T left north hB hr
      (logCornerMap_interior S.μ_pos hr hrx hry left north (z:=(t,s)) ht hs)
      (hb _ (logCornerMap_mem_collar S left north hr hrx hry (z:=(t,s)) ht hs))
  have hp(s:ℝ)(hs:0≤s)(hs':s<Real.pi/2) :
      Q (t,s)+conformalDot 1 a a (t,s)≤(10/axisSquareEta B)*(-conformalLaplacian 1 W (t,s)) := by
    have H : s∈Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [Real.pi_pos],hs'⟩
    exact energy_edge ⟨hs,hs'.le⟩ (logCornerQ_reflected_smooth S left north hr).continuous.continuousAt
      (logCornerA_reflected_smoothAt S T left north hr hrx hry (z:=(t,s)) ht H)
      (logCornerW_reflected_smoothAt S T left north hr hrx hry _ (z:=(t,s)) ht H) hi
  by_cases h : 0≤θ
  · exact hp θ h hθ.2
  · have hs : 0≤2*0-θ := by linarith
    have hs' : 2*0-θ<Real.pi/2 := by linarith [hθ.1]
    have H : (cornerThetaReflect 0 (t,θ)).2∈Ioo (-(Real.pi/2)) (Real.pi/2) :=
      ⟨by change -(Real.pi/2)<2*0-θ;linarith [Real.pi_pos],hs'⟩
    exact energy_reflect
      (logCornerA_reflected_smoothAt S T left north hr hrx hry ht H)
      (logCornerW_reflected_smoothAt S T left north hr hrx hry _ ht H)
      (logCornerQ_reflect (logCornerSigma_reflect_axis S left north r0))
      (logCornerA_reflect_axis S T left north r0)
      (logCornerW_reflect_axis S T left north r0 _) (hp _ hs hs')

theorem logCorner_horizon_retained_energy (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi)
    {z : OrbitPlane} (ht : 0≤z.1) (hθ : z.2∈Ioo 0 Real.pi) :
    logCornerQ S left north r0 z+conformalDot 1 (logCornerP S T left north r0)
      (logCornerP S T left north r0) z≤2*(-conformalLaplacian 1 (logCornerw S T left north r0) z) := by
  rcases z with ⟨t,θ⟩
  let Q := logCornerQ S left north r0
  let a := logCornerP S T left north r0
  let W := logCornerw S T left north r0
  have hi(s:ℝ)(hs:s∈Ioo 0 (Real.pi/2)) :
      Q (t,s)+conformalDot 1 a a (t,s)≤2*(-conformalLaplacian 1 W (t,s)) :=
    horizon_energy_interior S T left north hr
      (logCornerMap_interior S.μ_pos hr hrx hry left north (z:=(t,s)) ht hs)
  have hp(s:ℝ)(hs:0<s)(hs':s≤Real.pi/2) :
      Q (t,s)+conformalDot 1 a a (t,s)≤2*(-conformalLaplacian 1 W (t,s)) := by
    have H : s∈Ioo 0 Real.pi := ⟨hs,by linarith [Real.pi_pos]⟩
    exact energy_edge ⟨hs.le,hs'⟩ (logCornerQ_reflected_smooth S left north hr).continuous.continuousAt
      (logCornerP_reflected_smoothAt S T left north hr hrx hry (z:=(t,s)) ht H)
      (logCornerw_reflected_smoothAt S T left north hr hrx hry (z:=(t,s)) ht H) hi
  by_cases h : θ≤Real.pi/2
  · exact hp θ hθ.1 h
  · have hs : 0<2*(Real.pi/2)-θ := by linarith [hθ.2]
    have hs' : 2*(Real.pi/2)-θ≤Real.pi/2 := by linarith
    have H : (cornerThetaReflect (Real.pi/2) (t,θ)).2∈Ioo 0 Real.pi :=
      ⟨hs,by change 2*(Real.pi/2)-θ<Real.pi;linarith [hθ.1]⟩
    exact energy_reflect
      (logCornerP_reflected_smoothAt S T left north hr hrx hry ht H)
      (logCornerw_reflected_smoothAt S T left north hr hrx hry ht H)
      (logCornerQ_reflect (logCornerSigma_reflect_horizon S left north r0))
      (logCornerP_reflect_horizon S T left north r0)
      (logCornerw_reflect_horizon S T left north r0) (hp _ hs hs')

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
