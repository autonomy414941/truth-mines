/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLaplacian
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import Mathlib.Tactic

/-! # The genuine corner cylinder fields and equations

Time is normalized by the actual positive surface gravity at the
chosen horizon. The conformal factor is shifted exactly by log r,
and the transformed scalar equations and coercive bounds are
derived from the native ones.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerKappa (S:Space)(left:Bool):ℝ:=surfaceGravityProfile S (logCornerSide left,0)

theorem logCornerKappa_pos (S:Space)(left:Bool):0<logCornerKappa S left:=
  surfaceGravityProfile_pos S _

variable (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)

def logCornerR (z:OrbitPlane):ℝ:=(actualTargetBackground S T).ρ (logCornerMap S.μ left north r0 z)/logCornerKappa S left
def logCornerSigma (z:OrbitPlane):ℝ:=S.a (logCornerMap S.μ left north r0 z)+Real.log (logCornerRadius r0 z)
def logCornerA (z:OrbitPlane):ℝ:=nativeAxisLogLapse S (logCornerMap S.μ left north r0 z)-Real.log (logCornerKappa S left)
def logCornerP (z:OrbitPlane):ℝ:=(actualTargetBackground S T).p (logCornerMap S.μ left north r0 z)
def logCornerB (z:OrbitPlane):ℝ:=nativeAxisNormalizedTwist S T north (logCornerMap S.μ left north r0 z)
def logCornerQ (z:OrbitPlane):ℝ:=2*S.Λ*Real.exp (2*logCornerSigma S left north r0 z)
def logCornerW (η:ℝ)(z:OrbitPlane):ℝ:=nativeAxisSquarePotential S T north η (logCornerMap S.μ left north r0 z)+
  Real.log (logCornerRadius r0 z)-Real.log (logCornerKappa S left)
def logCornerw (z:OrbitPlane):ℝ:=(actualTargetBackground S T).q (logCornerMap S.μ left north r0 z)+Real.log (logCornerRadius r0 z)

theorem logCornerW_eq (η:ℝ)(z:OrbitPlane):
    logCornerW S T left north r0 η z=logCornerSigma S left north r0 z+logCornerA S left north r0 z-
      Real.log (1+(logCornerB S T left north r0 z)^2)-η*(logCornerB S T left north r0 z)^2:=by
  unfold logCornerW logCornerSigma logCornerA logCornerB nativeAxisSquarePotential nativeAxisBasePotential
  ring

theorem logCornerw_eq (z:OrbitPlane):
    logCornerw S T left north r0 z=logCornerSigma S left north r0 z+logCornerP S T left north r0 z:=by
  unfold logCornerw logCornerSigma logCornerP
  change (nativeRegularFields S T).conformalLogField _+_=_
  rw [nativeRegularFields_conformalLogField,native_p_logV]
  ring

theorem logCornerQ_eq {z:OrbitPlane}(hr:0<r0):
    logCornerQ S left north r0 z=(logCornerRadius r0 z)^2*(2*targetPotential (actualTargetBackground S T) (logCornerMap S.μ left north r0 z)):=by
  unfold logCornerQ logCornerSigma targetPotential
  have hp:0<logCornerRadius r0 z:=logCornerRadius_pos hr z
  have H:(actualTargetBackground S T).q (logCornerMap S.μ left north r0 z)-
      (actualTargetBackground S T).p (logCornerMap S.μ left north r0 z)=S.a (logCornerMap S.μ left north r0 z):=by
    change (nativeRegularFields S T).conformalLogField _-_=_
    rw [nativeRegularFields_conformalLogField,native_p_logV]
    ring
  rw [H,show 2*(S.a (logCornerMap S.μ left north r0 z)+Real.log (logCornerRadius r0 z))=
    2*S.a (logCornerMap S.μ left north r0 z)+(Real.log (logCornerRadius r0 z)+Real.log (logCornerRadius r0 z)) by ring,
    Real.exp_add,Real.exp_add,Real.exp_log hp]
  rw [show (actualTargetBackground S T).Λ=S.Λ by rfl]
  ring

theorem logCornerR_smooth:ContDiff ℝ ∞ (logCornerR S T left north r0):=
  ((nativeRegularFields S T).rho_smooth.comp (logCornerMap_smooth S.μ left north r0)).div_const _

theorem logCornerR_pos {z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    0<logCornerR S T left north r0 z:=
  div_pos (native_axis_rho_pos S T hz) (logCornerKappa_pos S left)

theorem logCorner_density_log_eq {z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    Real.log (logCornerR S T left north r0 z)=logCornerA S left north r0 z+logCornerP S T left north r0 z:=by
  let m:=logCornerMap S.μ left north r0
  have hp:=native_axis_rho_pos S T hz
  unfold logCornerR logCornerA logCornerP nativeAxisLogLapse
  rw [Real.log_div hp.ne' (logCornerKappa_pos S left).ne',native_p_logV]
  change Real.log ((nativeRegularFields S T).rho (m z))-_ =_
  rw [nativeRegularFields_rho,Real.log_mul (U_pos S hz).ne' (V_pos S hz).ne']
  ring

private theorem corner_lap_add (μ:ℝ){f g:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f z)(hg:ContDiffAt ℝ ∞ g z):
    conformalLaplacian μ (fun w=>f w+g w) z=conformalLaplacian μ f z+conformalLaplacian μ g z:=by
  simpa only [one_mul] using conformalLap_linear μ 1
    (hf.of_le (by simp:(2:ℕ∞ω)≤∞)) (hg.of_le (by simp:(2:ℕ∞ω)≤∞))

private theorem corner_lap_const (μ c:ℝ)(z:OrbitPlane):
    conformalLaplacian μ (fun _=>c) z=0:=by
  have H(i:Fin 2):directional (directions i) (fun _:OrbitPlane=>c)=(fun _=>0):=funext fun w=>directional_const _
  unfold conformalLaplacian dxConformal dyConformal
  rw [H 0,H 1]
  simp [directional_const]

private theorem corner_lap_scale (μ k:ℝ){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f z):
    conformalLaplacian μ (fun w=>k*f w) z=k*conformalLaplacian μ f z:=by
  have H:=conformalLap_linear μ k (g:=fun _=>0)
    (hf.of_le (by simp:(2:ℕ∞ω)≤∞)) contDiffAt_const
  simpa only [add_zero,corner_lap_const] using H

theorem logCorner_density_equations {z:OrbitPlane}(hr:0<r0)(hz:logCornerMap S.μ left north r0 z∈Exterior):
    let R:=logCornerR S T left north r0
    let Q:=logCornerQ S left north r0
    let f:=fun w=>Real.log (R w);
    -conformalLaplacian 1 R z=Q z*R z ∧
      -conformalLaplacian 1 f z=Q z+conformalDot 1 f f z:=by
  let m:=logCornerMap S.μ left north r0
  let A:=actualTargetBackground S T
  let R:=logCornerR S T left north r0
  let Q:=logCornerQ S left north r0
  let f:=fun w=>Real.log (R w)
  let κ:=logCornerKappa S left
  have rs:ContDiff ℝ ∞ A.ρ:=(nativeRegularFields S T).rho_smooth
  have hEq:laplacian S.μ A.ρ (m z)+2*targetPotential A (m z)*A.ρ (m z)=0:=
    (actualTargetBackground_equations S T hz).1
  have P:=logCornerPull_laplacian S.μ r0 left north (f:=A.ρ) (z:=z) rs.contDiffAt
  rw [flat_lap_eq S.μ rs.contDiffAt] at P
  have E:R=fun w=>κ⁻¹*(A.ρ∘m) w:=by
    funext w
    change A.ρ (m w)/κ=κ⁻¹*A.ρ (m w)
    ring
  have L:-conformalLaplacian 1 R z=Q z*R z:=by
    rw [E,corner_lap_scale 1 κ⁻¹ (rs.comp (logCornerMap_smooth S.μ left north r0)).contDiffAt,P,
      show Q z=(logCornerRadius r0 z)^2*(2*targetPotential A (m z)) from
        logCornerQ_eq S T left north r0 hr]
    change - (κ⁻¹*((logCornerRadius r0 z)^2*laplacian S.μ A.ρ (m z)))=
      ((logCornerRadius r0 z)^2*(2*targetPotential A (m z)))*(κ⁻¹*A.ρ (m z))
    linear_combination -(κ⁻¹*(logCornerRadius r0 z)^2)*hEq
  have Rp:0<R z:=logCornerR_pos S T left north r0 hz
  have Rsd:ContDiff ℝ ∞ R:=logCornerR_smooth S T left north r0
  have D(i:Fin 2):d 1 i f z=d 1 i R z/R z:=scalar_log_d 1 i (Rsd.differentiable (by simp) z) Rp.ne'
  change -conformalLaplacian 1 R z=Q z*R z∧-conformalLaplacian 1 f z=Q z+conformalDot 1 f f z
  refine ⟨L,?_⟩
  have H:=scalar_log_lap 1 Rsd.contDiffAt Rp.ne'
  change conformalLaplacian 1 f z= -(R z)⁻¹^2*conformalDot 1 R R z+(R z)⁻¹*conformalLaplacian 1 R z at H
  rw [H,dot_eq_dsum 1,dot_eq_dsum 1]
  simp only [Fin.sum_univ_two,D]
  rw [show conformalLaplacian 1 R z= -(Q z*R z) by linarith only [L]]
  field_simp [Rp.ne']
  ring

/-- Actual transformed density, horizon, and axis potentials. -/
theorem logCorner_potential_laplacians (η:ℝ){z:OrbitPlane}(hr:0<r0)(hz:logCornerMap S.μ left north r0 z∈Exterior):
    conformalLaplacian 1 (logCornerW S T left north r0 η) z=
      (logCornerRadius r0 z)^2*conformalLaplacian S.μ (nativeAxisSquarePotential S T north η) (logCornerMap S.μ left north r0 z) ∧
    conformalLaplacian 1 (logCornerw S T left north r0) z=
      (logCornerRadius r0 z)^2*conformalLaplacian S.μ (actualTargetBackground S T).q (logCornerMap S.μ left north r0 z):=by
  let m:=logCornerMap S.μ left north r0
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  let V:=nativeAxisSquarePotential S T north η
  have bs:=native_b_data S T north hz
  have as:ContDiffAt ℝ ∞ (nativeAxisBasePotential S) (m z):=
    S.a_smooth.contDiffAt.add ((U_smooth S).contDiffAt.log (U_pos S hz).ne')
  have Vs:ContDiffAt ℝ ∞ V (m z):=
    (as.sub ((contDiffAt_const.add (bs.pow 2)).log (by positivity))).sub (contDiffAt_const.mul (bs.pow 2))
  have qs:ContDiffAt ℝ ∞ A.q (m z):=(nativeRegularFields S T).conformalLogField_smoothOn.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz)
  have ms:=logCornerMap_smooth S.μ left north r0
  have rs:=logCorner_logRadius_smooth hr
  change conformalLaplacian 1 (fun w=>(V∘m) w+Real.log (logCornerRadius r0 w)-Real.log (logCornerKappa S left)) z=_ ∧
    conformalLaplacian 1 (fun w=>(A.q∘m) w+Real.log (logCornerRadius r0 w)) z=_
  constructor
  · rw [flat_lap_sub 1 ((Vs.comp z ms.contDiffAt).add rs.contDiffAt) contDiffAt_const,
      corner_lap_const,sub_zero,corner_lap_add 1 (Vs.comp z ms.contDiffAt) rs.contDiffAt,
      logCorner_logRadius_laplacian hr,add_zero,logCornerPull_laplacian _ _ _ _ Vs]
  · rw [corner_lap_add 1 (qs.comp z ms.contDiffAt) rs.contDiffAt,
      logCorner_logRadius_laplacian hr,add_zero,logCornerPull_laplacian _ _ _ _ qs]

/-- Exact transported coercivity on the physical cylinder. Here E is
the actual density of conformal energy multiplied by r², as dictated
by the actual conformal derivative transformation. -/
theorem logCorner_coercivity {B:ℝ}(hB:0≤B){z:OrbitPlane}(hr:0<r0)
    (hz:logCornerMap S.μ left north r0 z∈Exterior)(hb:|logCornerB S T left north r0 z|≤B):
    let m:=logCornerMap S.μ left north r0
    let A:=actualTargetBackground S T
    let p:=m z
    let E:=(logCornerRadius r0 z)^2*(2*targetPotential A p+
      (∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
      (∑i:Fin 2,(targetB S.μ A i p)^2)+
      (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2))
    axisSquareEta B/10*E≤ -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z ∧
      -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z≤40*E:=by
  obtain ⟨L,U⟩:=nativeAxisSquare_coercive S T north hB hz hb
  obtain ⟨W,_⟩:=logCorner_potential_laplacians S T left north r0 (axisSquareEta B) hr hz
  rw [W]
  constructor
  · have H:=mul_le_mul_of_nonneg_left L (sq_nonneg (logCornerRadius r0 z))
    nlinarith only [H]
  · have H:=mul_le_mul_of_nonneg_left U (sq_nonneg (logCornerRadius r0 z))
    nlinarith only [H]

theorem logCorner_horizonPotential_equation {z:OrbitPlane}(hr:0<r0)(hz:logCornerMap S.μ left north r0 z∈Exterior):
    let m:=logCornerMap S.μ left north r0
    let A:=actualTargetBackground S T;
    -conformalLaplacian 1 (logCornerw S T left north r0) z=
      (logCornerRadius r0 z)^2*(targetPotential A (m z)+
        (∑i:Fin 2,(d S.μ i A.p (m z))^2)+(∑i:Fin 2,(targetB S.μ A i (m z))^2)):=by
  obtain ⟨_,_,H⟩:=nativeAxisBase_equations S T north hz
  obtain ⟨_,W⟩:=logCorner_potential_laplacians S T left north r0 0 hr hz
  rw [W]
  linear_combination (logCornerRadius r0 z)^2*H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
