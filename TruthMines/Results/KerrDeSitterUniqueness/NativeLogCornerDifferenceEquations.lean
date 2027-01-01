/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskDriftDifferenceCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFields
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskDriftDifferenceCutoff
import Mathlib.Tactic

/-! # The relative logarithmic potential and its genuine corner drift

The original positive orbit density determines the drift. Its
logarithm and the axial logarithm satisfy the exact target equations.
Subtracting yields the bounded-difference equation whenever the
difference is bounded, and adding the actual normalized twist square
gives the subharmonic sign. The corner change of variable transports
both with the true radius-squared factor. The cutoff inequality is
conditional on the stated difference bound; no uniform bound is inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem log_drift_expand (μ : ℝ) {ρ f : OrbitPlane→ℝ} {z : OrbitPlane}
    (hρ : DifferentiableAt ℝ ρ z) (hρ0 : ρ z≠0) :
    drift μ ρ f z=conformalLaplacian μ f z+
      conformalDot μ (fun w=>Real.log (ρ w)) f z := by
  unfold drift
  rw [dot_eq_dsum μ,dot_eq_dsum μ]
  simp only [Fin.sum_univ_two,scalar_log_d μ _ hρ hρ0]
  ring

private theorem shift_d (μ c : ℝ) {f : OrbitPlane→ℝ} {z : OrbitPlane}
    (hf : DifferentiableAt ℝ f z) (i:Fin 2) :
    d μ i (fun w=>f w+c) z=d μ i f z := by
  rw [d_sumTwo μ i hf (differentiableAt_const c)]
  simp [d,directional_const]

private theorem shift_lap (μ c : ℝ) {f : OrbitPlane→ℝ} {z : OrbitPlane}
    (hf : ContDiffAt ℝ ∞ f z) :
    conformalLaplacian μ (fun w=>f w+c) z=conformalLaplacian μ f z := by
  rw [corner_lap_add μ hf contDiffAt_const,corner_lap_const,add_zero]

/-- The weighted equation and the square correction on the original exterior. -/
theorem nativeAxis_logDifference_equations (S : Space) (T : GlobalTwist S)
    (north : Bool) {z : OrbitPlane} (hz : z∈Exterior) :
    let A:=actualTargetBackground S T
    let h:=fun w=>A.p w-nativeAxisLogLapse S w
    let b:=nativeAxisNormalizedTwist S T north
    drift S.μ A.ρ h z= -4*targetTwistEnergy S.μ A z ∧
      0≤drift S.μ A.ρ (fun w=>h w+(b w)^2) z := by
  let μ:=S.μ
  let A:=actualTargetBackground S T
  let a:=nativeAxisLogLapse S
  let h:=fun w=>A.p w-a w
  let b:=nativeAxisNormalizedTwist S T north
  let f:=fun w=>Real.log (A.ρ w)
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have ρs:ContDiffAt ℝ ∞ A.ρ z:=(nativeRegularFields S T).rho_smooth.contDiffAt
  have ps:ContDiffAt ℝ ∞ A.p z:=(nativeRegularFields S T).logAxial_smoothOn.contDiffAt (O.mem_nhds hz)
  have Ys:ContDiffAt ℝ ∞ A.Y z:=T.smooth.contDiffAt
  have as:ContDiffAt ℝ ∞ a z:=(U_smooth S).contDiffAt.log (U_pos S hz).ne'
  have bs:=native_b_data S T north hz
  have ρp:0<A.ρ z:=native_axis_rho_pos S T hz
  have fs:ContDiffAt ℝ ∞ f z:=ρs.log ρp.ne'
  have H:=native_axis_f_germ S T hz
  have hR:laplacian μ A.ρ z= -2*targetPotential A z*A.ρ z:=
    (targetEquations_semilinear μ A ρs ps Ys ρp (actualTargetBackground_equations S T hz)).1
  rw [←flat_lap_eq μ ρs] at hR
  have hP:drift μ A.ρ A.p z= -targetPotential A z-2*targetTwistEnergy μ A z:=
    (targetRelativeTwist_weighted_equation μ A (relativeAxisTwistValue T north)
      ρs ps Ys ρp (actualTargetBackground_equations S T hz)).1
  have df(i:Fin 2):d μ i f z=d μ i A.ρ z/A.ρ z:=
    scalar_log_d μ i (ρs.differentiableAt (by simp)) ρp.ne'
  have hF:drift μ A.ρ f z= -2*targetPotential A z:=by
    rw [log_drift_expand μ (ρs.differentiableAt (by simp)) ρp.ne',
      scalar_log_lap μ ρs ρp.ne',hR,dot_eq_dsum μ,dot_eq_dsum μ]
    dsimp only [f] at df ⊢
    simp only [Fin.sum_univ_two,df]
    field_simp [ρp.ne']
    ring
  have hA:drift μ A.ρ a z+drift μ A.ρ A.p z=drift μ A.ρ f z:=by
    rw [drift_germ_eq μ (ρs.differentiableAt (by simp)) ρp.ne'
      (fs.of_le (by simp)) ((as.add ps).of_le (by simp)) H]
    simpa only [one_mul] using (drift_linear μ 1 A.ρ
      (as.of_le (by simp:(2:ℕ∞ω)≤∞)) (ps.of_le (by simp))).symm
  have hL:drift μ A.ρ h z= -4*targetTwistEnergy μ A z:=by
    rw [show h=(fun w=>(-1:ℝ)*a w+A.p w) by funext w;dsimp [h];ring,
      drift_linear μ (-1) A.ρ (as.of_le (by simp)) (ps.of_le (by simp))]
    linarith only [hA,hP,hF]
  change drift μ A.ρ h z=_ ∧ 0≤drift μ A.ρ (fun w=>h w+(b w)^2) z
  refine ⟨hL,?_⟩
  have L:=drift_linear μ 1 A.ρ ((ps.sub as).of_le (by simp:(2:ℕ∞ω)≤∞))
    ((bs.pow 2).of_le (by simp:(2:ℕ∞ω)≤∞))
  simp only [one_mul] at L
  change drift μ A.ρ (fun w=>h w+(b w)^2) z=
    drift μ A.ρ h z+drift μ A.ρ (fun w=>(b w)^2) z at L
  rw [L,hL]
  have B:=nativeAxisNormalizedTwist_square_ge S T north hz
  change 4*targetTwistEnergy μ A z≤drift μ A.ρ (fun w=>(b w)^2) z at B
  linarith only [B]

private theorem corner_logDrift_pull (S : Space) (T : GlobalTwist S)
    (left north : Bool) (r0 : ℝ) {g : OrbitPlane→ℝ} (c : ℝ) {z : OrbitPlane}
    (hz:logCornerMap S.μ left north r0 z∈Exterior)
    (hg:ContDiffAt ℝ ∞ g (logCornerMap S.μ left north r0 z)) :
    let m:=logCornerMap S.μ left north r0
    let R:=logCornerR S T left north r0
    let q:=fun w=>g (m w)+c
    conformalLaplacian 1 q z+conformalDot 1 (fun w=>Real.log (R w)) q z=
      (logCornerRadius r0 z)^2*drift S.μ (actualTargetBackground S T).ρ g (m z) := by
  let m:=logCornerMap S.μ left north r0
  let R:=logCornerR S T left north r0
  let A:=actualTargetBackground S T
  let f:=fun w=>Real.log (A.ρ w)
  let q:=fun w=>g (m w)+c
  have ms:=logCornerMap_smooth S.μ left north r0
  have gs:ContDiffAt ℝ ∞ (g∘m) z:=hg.comp z ms.contDiffAt
  have ρs:ContDiffAt ℝ ∞ A.ρ (m z):=(nativeRegularFields S T).rho_smooth.contDiffAt
  have ρp:0<A.ρ (m z):=native_axis_rho_pos S T hz
  have fs:ContDiffAt ℝ ∞ f (m z):=ρs.log ρp.ne'
  have fp:ContDiffAt ℝ ∞ (f∘m) z:=fs.comp z ms.contDiffAt
  have germ:(fun w=>Real.log (R w))=ᶠ[𝓝 z] (fun w=>(f∘m) w+(-Real.log (logCornerKappa S left))):=by
    filter_upwards [ms.continuous.continuousAt.tendsto.eventually
      ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz)] with w hw
    change Real.log (A.ρ (m w)/logCornerKappa S left)=_
    rw [Real.log_div (native_axis_rho_pos S T hw).ne' (logCornerKappa_pos S left).ne']
    dsimp [f,Function.comp_def]
    ring
  have D(i:Fin 2):d 1 i (fun w=>Real.log (R w)) z=d 1 i (f∘m) z:=by
    rw [d_local_eq 1 i germ,shift_d 1 _ (fp.differentiableAt (by simp))]
  have Dq(i:Fin 2):d 1 i q z=d 1 i (g∘m) z:=shift_d 1 c (gs.differentiableAt (by simp)) i
  have dot:conformalDot 1 (fun w=>Real.log (R w)) q z=conformalDot 1 (f∘m) (g∘m) z:=by
    rw [dot_eq_dsum 1,dot_eq_dsum 1]
    simp only [D,Dq]
  change conformalLaplacian 1 q z+conformalDot 1 (fun w=>Real.log (R w)) q z=_
  rw [show conformalLaplacian 1 q z=conformalLaplacian 1 (g∘m) z from shift_lap 1 c gs,
    dot,logCornerPull_laplacian S.μ r0 left north hg,
    logCornerPull_dot S.μ r0 left north (fs.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    log_drift_expand S.μ (ρs.differentiableAt (by simp)) ρp.ne',dot_eq_dsum S.μ]
  unfold targetGradientDot
  ring

/-- The genuine normalized corner difference P−A. -/
def logCornerDifference (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)
    (z:OrbitPlane):ℝ:=logCornerP S T left north r0 z-logCornerA S left north r0 z

/-- The actual twist source after the physical radius-squared change. -/
def logCornerTwistSource (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)
    (z:OrbitPlane):ℝ:=(logCornerRadius r0 z)^2*
      targetTwistEnergy S.μ (actualTargetBackground S T) (logCornerMap S.μ left north r0 z)

theorem logCornerTwistSource_nonneg (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)
    (z:OrbitPlane):0≤logCornerTwistSource S T left north r0 z:=by
  unfold logCornerTwistSource
  rw [targetTwistEnergy_eq_sum_B]
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)

private theorem corner_difference_smooth (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)
    {z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    ContDiffAt ℝ ∞ (logCornerDifference S T left north r0) z := by
  let m:=logCornerMap S.μ left north r0
  have ps:=((nativeRegularFields S T).logAxial_smoothOn.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz))
  have as:ContDiffAt ℝ ∞ (nativeAxisLogLapse S) (m z):=
    (U_smooth S).contDiffAt.log (U_pos S hz).ne'
  have ms:ContDiffAt ℝ ∞ m z:=(logCornerMap_smooth S.μ left north r0).contDiffAt
  exact (ps.comp z ms).sub ((as.comp z ms).sub contDiffAt_const)

private theorem corner_b_smooth (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)
    {z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    ContDiffAt ℝ ∞ (logCornerB S T left north r0) z :=
  (native_b_data S T north hz).comp z (logCornerMap_smooth S.μ left north r0).contDiffAt

/-- The two literal drift equations on the true logarithmic chart. -/
theorem logCorner_logDifference_orbitEquations (S:Space)(T:GlobalTwist S)
    (left north:Bool)(r0:ℝ){z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    let h:=logCornerDifference S T left north r0
    let f:=fun w=>Real.log (logCornerR S T left north r0 w)
    let b:=logCornerB S T left north r0
    conformalLaplacian 1 h z+conformalDot 1 f h z= -4*logCornerTwistSource S T left north r0 z ∧
      0≤conformalLaplacian 1 (fun w=>h w+(b w)^2) z+
        conformalDot 1 f (fun w=>h w+(b w)^2) z := by
  let m:=logCornerMap S.μ left north r0
  let A:=actualTargetBackground S T
  let q:=fun w=>A.p w-nativeAxisLogLapse S w
  let b:=nativeAxisNormalizedTwist S T north
  let c:=Real.log (logCornerKappa S left)
  have ps:ContDiffAt ℝ ∞ A.p (m z):=(nativeRegularFields S T).logAxial_smoothOn.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz)
  have as:ContDiffAt ℝ ∞ (nativeAxisLogLapse S) (m z):=
    (U_smooth S).contDiffAt.log (U_pos S hz).ne'
  have qs:ContDiffAt ℝ ∞ q (m z):=ps.sub as
  have bs:=native_b_data S T north hz
  obtain ⟨H,K⟩:=nativeAxis_logDifference_equations S T north hz
  change drift S.μ A.ρ q (m z)=_ at H
  change 0≤drift S.μ A.ρ (fun w=>q w+(b w)^2) (m z) at K
  have C:=corner_logDrift_pull S T left north r0 c hz qs
  have D:=corner_logDrift_pull S T left north r0 c hz (qs.add (bs.pow 2))
  have e₁:logCornerDifference S T left north r0=(fun w=>q (m w)+c):=by
    funext w
    unfold logCornerDifference logCornerP logCornerA q c
    ring
  have e₂:(fun w=>logCornerDifference S T left north r0 w+(logCornerB S T left north r0 w)^2)=
      (fun w=>(q (m w)+(b (m w))^2)+c):=by
    funext w
    rw [e₁]
    change q (m w)+c+(b (m w))^2=_
    ring
  dsimp only at C D ⊢
  constructor
  · rw [e₁,C,H]
    unfold logCornerTwistSource
    ring
  · rw [e₂,D]
    exact mul_nonneg (sq_nonneg _) K


private theorem cornerPacked_dot {f g:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (euclideanPlane z))
    (hg:DifferentiableAt ℝ g (euclideanPlane z)):
    ⟪planarGradient (f∘euclideanPlane) z,planarGradient (g∘euclideanPlane) z⟫_ℝ=
      conformalDot 1 f g (euclideanPlane z):=by
  rw [LocalDisk.grad_inner,Fin.sum_univ_two,plane_partial hf 0,plane_partial hf 1,
    plane_partial hg 0,plane_partial hg 1]
  change _=1⁻¹^2*(orbD 0 f (euclideanPlane z)*orbD 0 g (euclideanPlane z))+
    orbD 1 f (euclideanPlane z)*orbD 1 g (euclideanPlane z)
  ring

/-- The actual open interior region of the packed corner. -/
def logCornerDifferenceDomain (S:Space)(left north:Bool)(r0:ℝ):Set E₂:=
  (logCornerMap S.μ left north r0∘euclideanPlane) ⁻¹' Exterior

theorem logCornerDifferenceDomain_open (S:Space)(left north:Bool)(r0:ℝ):
    IsOpen (logCornerDifferenceDomain S left north r0):=
  (isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).preimage
    ((logCornerMap_smooth S.μ left north r0).continuous.comp euclideanPlane.continuous)

/-- The native equations in the Euclidean plane, with actual derivatives
and the actual rescaled nonnegative twist source. -/
theorem logCorner_logDifference_equations (S:Space)(T:GlobalTwist S)
    (left north:Bool)(r0:ℝ){z:E₂}(hz:z∈logCornerDifferenceDomain S left north r0):
    let h:=logCornerDifference S T left north r0∘euclideanPlane
    let f:=(fun w=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
    let b:=logCornerB S T left north r0∘euclideanPlane
    Laplacian.laplacian h z+⟪planarGradient f z,planarGradient h z⟫_ℝ=
      -4*logCornerTwistSource S T left north r0 (euclideanPlane z) ∧
    0≤Laplacian.laplacian (fun w=>h w+(b w)^2) z+
      ⟪planarGradient f z,planarGradient (fun w=>h w+(b w)^2) z⟫_ℝ:=by
  let h:=logCornerDifference S T left north r0
  let f:=fun w=>Real.log (logCornerR S T left north r0 w)
  let b:=logCornerB S T left north r0
  have hw:logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior:=hz
  have hs:ContDiffAt ℝ ∞ h (euclideanPlane z):=corner_difference_smooth S T left north r0 hw
  have fs:ContDiffAt ℝ ∞ f (euclideanPlane z):=
    (logCornerR_smooth S T left north r0).contDiffAt.log
      (logCornerR_pos S T left north r0 hw).ne'
  have bs:ContDiffAt ℝ ∞ b (euclideanPlane z):=corner_b_smooth S T left north r0 hw
  have ks:ContDiffAt ℝ ∞ (fun w=>h w+(b w)^2) (euclideanPlane z):=hs.add (bs.pow 2)
  obtain ⟨H,K⟩:=logCorner_logDifference_orbitEquations S T left north r0 hw
  change Laplacian.laplacian (h∘euclideanPlane) z+
    ⟪planarGradient (f∘euclideanPlane) z,planarGradient (h∘euclideanPlane) z⟫_ℝ=_ ∧
    0≤Laplacian.laplacian ((fun w=>h w+(b w)^2)∘euclideanPlane) z+
    ⟪planarGradient (f∘euclideanPlane) z,
      planarGradient ((fun w=>h w+(b w)^2)∘euclideanPlane) z⟫_ℝ
  rw [cornerPacked_laplacian hs,cornerPacked_laplacian ks,
    cornerPacked_dot (fs.differentiableAt (by simp)) (hs.differentiableAt (by simp)),
    cornerPacked_dot (fs.differentiableAt (by simp)) (ks.differentiableAt (by simp))]
  exact ⟨H,K⟩

private theorem corner_source_continuousAt (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0:ℝ){z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    ContinuousAt (logCornerTwistSource S T left north r0) z:=by
  let m:=logCornerMap S.μ left north r0
  let A:=actualTargetBackground S T
  have ps:ContDiffAt ℝ ∞ A.p (m z):=(nativeRegularFields S T).logAxial_smoothOn.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz)
  have Ys:ContDiffAt ℝ ∞ A.Y (m z):=T.smooth.contDiffAt
  have hD:ContinuousAt (fun w=>targetGradientDot S.μ A.Y A.Y w) (m z):=by
    unfold targetGradientDot
    simp only [Fin.sum_univ_two]
    exact ((d_smoothAt S.μ 0 Ys).continuousAt.mul (d_smoothAt S.μ 0 Ys).continuousAt).add
      ((d_smoothAt S.μ 1 Ys).continuousAt.mul (d_smoothAt S.μ 1 Ys).continuousAt)
  have hc:ContinuousAt (targetTwistEnergy S.μ A) (m z):=by
    unfold targetTwistEnergy
    have hd:ContinuousAt (fun w=>(-4:ℝ)*A.p w) (m z):=
      continuousAt_const.mul ps.continuousAt
    have he:ContinuousAt (fun w=>Real.exp (-4*A.p w)) (m z):=
      Real.continuous_exp.continuousAt.comp hd
    exact ((continuousAt_const.mul he).mul hD)
  unfold logCornerTwistSource
  exact ((logCornerRadius_smooth r0).continuous.continuousAt.pow 2).mul
    (hc.comp (logCornerMap_smooth S.μ left north r0).continuous.continuousAt)

/-- The actual (4.7) cutoff estimate on any open subregion of
the genuine chart, conditional only on the explicit local difference
bound and smooth compact test. Source integrability follows from the
actual smooth geometric fields on the support. -/
theorem logCorner_logDifference_cutoff_energy (S:Space)(T:GlobalTwist S)
    (left north:Bool)(r0:ℝ){U:Set E₂}(hU:IsOpen U)
    (hsub:U⊆logCornerDifferenceDomain S left north r0)
    {B:ℝ}(hB:0≤B)(φ:E₂→ℝ)(hφ:IsSmoothTestOn U φ)
    (hBound:∀z∈U,|logCornerDifference S T left north r0 (euclideanPlane z)|≤B):
    let h:=logCornerDifference S T left north r0∘euclideanPlane
    let f:=(fun w=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
    let G:=logCornerTwistSource S T left north r0∘euclideanPlane
    (∫ z,φ z^2*‖planarGradient h z‖^2)≤
      (2*(4*B^2+B^2+4*B+1))*
        ((∫ z,‖planarGradient φ z‖^2)+(∫ z,φ z^2*‖planarGradient f z‖^2)+(∫ z,φ z^2*G z)):=by
  let h:=logCornerDifference S T left north r0∘euclideanPlane
  let f:=(fun w=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
  let G:=logCornerTwistSource S T left north r0∘euclideanPlane
  have hh:ContDiffOn ℝ ∞ h U:=by
    intro z hz
    exact ((corner_difference_smooth S T left north r0 (hsub hz)).comp z
      euclideanPlane.contDiff.contDiffAt).contDiffWithinAt
  have hf:ContDiffOn ℝ ∞ f U:=by
    intro z hz
    exact (((logCornerR_smooth S T left north r0).contDiffAt.log
      (logCornerR_pos S T left north r0 (hsub hz)).ne').comp z
      euclideanPlane.contDiff.contDiffAt).contDiffWithinAt
  have hc:ContinuousOn G U:=by
    intro z hz
    exact ((corner_source_continuousAt S T left north r0 (hsub hz)).comp
      euclideanPlane.continuous.continuousAt).continuousWithinAt
  have hi:IntegrableOn G (tsupport φ) volume:=
    (hc.mono hφ.2.2).integrableOn_compact hφ.2.1
  apply LocalDisk.drift_difference_cutoff_energy hU hB h f G φ hh hf hφ hi
  intro z hz
  exact ⟨hBound z hz,logCornerTwistSource_nonneg S T left north r0 (euclideanPlane z),
    (logCorner_logDifference_equations S T left north r0 (hsub hz)).1⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
