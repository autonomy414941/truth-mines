/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetSemilinearEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMovingResidualTransport
public import TruthMines.Results.KerrDeSitterUniqueness.RegularConstraintPropagation
import Mathlib.Tactic

/-! # Genuine scalar jets of arbitrary regular trial fields

These are off-shell identities for the sine-factor radius, logarithmic
axial radius, conformal field, and quartic-pole twist of an arbitrary
smooth reflected trial. They are not restricted to a pre-existing
Einstein spacetime. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F:RegularTrialFields)

def cotCoordinate (i:OrbitSlot)(p:OrbitPlane):ℝ:=cosineCoord i p/sineCoord i p

theorem sineCoord_ne {p:OrbitPlane}(hp:p∈Exterior)(i:OrbitSlot):
    sineCoord i p≠0:=by
  fin_cases i
  · exact (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  · exact (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'

theorem rho_pos {p:OrbitPlane}(hp:p∈Exterior):0<F.rho p:=by
  unfold rho H
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (Real.exp_pos _))

/-- The actual radius first and second jets, in either coordinate
direction, follow from the previously proved sine-exponential ratios
because the other sine factor is constant in that direction. -/
theorem trial_rho_sameDir {p:OrbitPlane}(hp:p∈Exterior)(i:OrbitSlot):
    orbD i F.rho p=F.rho p*(orbD i F.r p+cotCoordinate i p)∧
    orbD i (orbD i F.rho) p=F.rho p*(orbD i (orbD i F.r) p+
      (orbD i F.r p)^2+2*cotCoordinate i p*orbD i F.r p-1):=by
  let j:OrbitSlot:=if i=0 then 1 else 0
  have hij:i≠j:=by fin_cases i <;> simp [j]
  have E:F.rho=fun q=>sineCoord j q*sineExp i F.r q:=by
    funext q
    fin_cases i
    · simp [j,rho,H,sineCoord,sineExp]
    · simp [j,rho,H,sineCoord,sineExp]; ring
  have dz(q:OrbitPlane):orbD i (sineCoord j) q=0:=by rw [sineCoord_first,ite_eq_right hij]
  have se:ContDiff ℝ ∞ (sineExp i F.r):=
    (sineCoord_smooth i).mul (Real.contDiff_exp.comp F.r_smooth)
  have a:orbD i F.rho=fun q=>sineCoord j q*orbD i (sineExp i F.r) q:=by
    funext q
    rw [E,orbD_mul (F:=sineCoord j) (H:=sineExp i F.r) (sineCoord_smooth j) se,dz,zero_mul,zero_add]
  have b:orbD i (orbD i F.rho) p=sineCoord j p*orbD i (orbD i (sineExp i F.r)) p:=by
    rw [a,orbD_mul (F:=sineCoord j) (H:=orbD i (sineExp i F.r)) (sineCoord_smooth j)
      (orbD_smooth se i),dz,zero_mul,zero_add]
  have nz:sineExp i F.r p≠0:=mul_ne_zero (sineCoord_ne hp i) (Real.exp_ne_zero _)
  have A:orbD i (sineExp i F.r) p=(orbD i F.r p+cotCoordinate i p)*sineExp i F.r p:=
    (div_eq_iff nz).mp (by simpa [cotCoordinate] using sineExp_ratio F.r_smooth i i (sineCoord_ne hp i))
  have B:orbD i (orbD i (sineExp i F.r)) p=
      (orbD i (orbD i F.r) p+(orbD i F.r p)^2+2*cotCoordinate i p*orbD i F.r p-1)*sineExp i F.r p:=
    (div_eq_iff nz).mp (by
      have h:=sineExp_second_ratio F.r_smooth i i (sineCoord_ne hp i)
      simp at h
      unfold cotCoordinate
      linarith)
  constructor
  · rw [a]
    change sineCoord j p*orbD i (sineExp i F.r) p=_
    rw [A,E];ring
  · rw [b,B,E];ring

private theorem cotY_derivative {p:OrbitPlane}(hs:Real.sin p.2≠0):
    HasFDerivAt cotY ((-(1/(Real.sin p.2)^2):ℝ)•ContinuousLinearMap.snd ℝ ℝ ℝ) p:=by
  have h:HasDerivAt (fun y=>Real.cos y/Real.sin y) (-(1/(Real.sin p.2)^2)) p.2:=by
    convert (Real.hasDerivAt_cos p.2).div (Real.hasDerivAt_sin p.2) hs using 1
    field_simp [hs]
    nlinarith [Real.sin_sq_add_cos_sq p.2]
  exact h.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

theorem trial_logAxial_second {p:OrbitPlane}(hp:p∈Exterior):
    orbD 0 (orbD 0 F.logAxial) p=orbD 0 (orbD 0 F.a) p ∧
    orbD 1 (orbD 1 F.logAxial) p=orbD 1 (orbD 1 F.a) p-1/(Real.sin p.2)^2:=by
  have E0:orbD 0 F.logAxial=ᶠ[𝓝 p] orbD 0 F.a:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    simpa using F.orbD_logAxial hq 0
  have E1:orbD 1 F.logAxial=ᶠ[𝓝 p] fun q=>orbD 1 F.a q+cotY q:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    simpa [cotY] using F.orbD_logAxial hq 1
  have C:=cotY_derivative (sineCoord_ne hp 1)
  constructor
  · exact directional_congr _ E0
  · change directional (planarBasis 1) (orbD 1 F.logAxial) p=_
    rw [directional_congr _ E1,
      directional_add_real _ ((orbD_smooth F.a_smooth 1).differentiable (by simp) p) C.differentiableAt]
    unfold directional
    rw [C.fderiv]
    simp [planarBasis]
    rfl

theorem trial_twist_second (J:ℝ){p:OrbitPlane}(hp:p∈Exterior):
    orbD 0 (orbD 0 (F.twist J)) p=(Real.sin p.2)^4*orbD 0 (orbD 0 F.W) p ∧
    orbD 1 (orbD 1 (F.twist J)) p-3*cotY p*orbD 1 (F.twist J) p=
      (Real.sin p.2)^4*(orbD 1 (orbD 1 F.W) p+5*cotY p*orbD 1 F.W p-4*F.W p):=by
  have hy:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  have si0:orbD 0 (fun q:OrbitPlane=>Real.sin q.2) p=0:=sineCoord_first 1 0 p
  have si1:orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2:=sineCoord_first 1 1 p
  have E0:orbD 0 (F.twist J)=fun q=>(Real.sin q.2)^4*orbD 0 F.W q:=
    funext fun q=>(F.twist_rates J q).1
  have E1:orbD 1 (F.twist J)=fun q=>(Real.sin q.2)^3*twistRegularPolar J F.W q:=
    funext fun q=>(F.twist_rates J q).2
  constructor
  · rw [E0,orbD_mul (si.pow 4) (orbD_smooth F.W_smooth 0),orbD_pow si 4,si0]
    ring
  · rw [E1,orbD_mul (si.pow 3) (regularTwist_polar_smooth J F.W_smooth),
      orbD_pow si 3,si1,regularTwist_polar_rate J F.W_smooth]
    unfold cotY
    norm_num
    field_simp [hy]
    ring

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
