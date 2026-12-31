/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularConstraintExtension
public import TruthMines.Results.KerrDeSitterUniqueness.RectangleConstraintUniqueness
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Identification with the actual off-shell constraint

The regular real and imaginary expressions extend the Routhian
quadratic differential itself, not a different smooth field.
The rectangular uniqueness theorem therefore removes the genuine
constraint when the scalar residuals vanish. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F:RegularTrialFields)

def logAxial (p:OrbitPlane):ℝ:=Real.log (F.axial p)
def routhianTargetLog (p:OrbitPlane):ℝ:=2*F.logAxial p
def conformalLogField (p:OrbitPlane):ℝ:=F.logAxial p+F.b p

theorem axial_smooth:ContDiff ℝ ∞ F.axial:=
  (sineCoord_smooth 1).mul (Real.contDiff_exp.comp F.a_smooth)

theorem axial_pos {p:OrbitPlane}(hp:p∈Exterior):0<F.axial p:=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (Real.exp_pos _)

theorem twist_smooth (J:ℝ):ContDiff ℝ ∞ (F.twist J):=
  (referenceTwist_smooth J).add (((sineCoord_smooth 1).pow 4).mul F.W_smooth)

theorem orbD_logAxial {p:OrbitPlane}(hp:p∈Exterior)(j:OrbitSlot):
    orbD j F.logAxial p=orbD j F.a p+
      (if j=1 then Real.cos p.2/Real.sin p.2 else 0):=by
  have H:=((F.axial_smooth.differentiable (by simp) p).hasFDerivAt.log (F.axial_pos hp).ne')
  change HasFDerivAt F.logAxial _ p at H
  have E:orbD j F.logAxial p=orbD j F.axial p/F.axial p:=by
    unfold orbD
    rw [H.fderiv]
    simp [div_eq_mul_inv,mul_comm]
  rw [E]
  exact sineExp_ratio F.a_smooth 1 j (p:=p)
    (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'

private theorem twist_rates (J:ℝ)(p:OrbitPlane):
    orbD 0 (F.twist J) p=(Real.sin p.2)^4*orbD 0 F.W p ∧
    orbD 1 (F.twist J) p=(Real.sin p.2)^3*twistRegularPolar J F.W p:=by
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  have si0:orbD 0 (fun q:OrbitPlane=>Real.sin q.2) p=0:=sineCoord_first 1 0 p
  have si1:orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2:=sineCoord_first 1 1 p
  unfold twist
  constructor
  · rw [orbD_add (referenceTwist_smooth _) ((si.pow 4).mul F.W_smooth),
      orbD_mul (si.pow 4) F.W_smooth,orbD_pow si 4,referenceTwist_x,si0]
    ring
  · rw [orbD_add (referenceTwist_smooth _) ((si.pow 4).mul F.W_smooth),
      orbD_mul (si.pow 4) F.W_smooth,orbD_pow si 4,referenceTwist_y,si1]
    unfold twistRegularPolar
    norm_num
    ring

private theorem rho_x (p:OrbitPlane):
    orbD 0 F.rho p=Real.sin p.2*orbD 0 F.H p:=by
  unfold rho
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  rw [orbD_mul si F.H_smooth,show orbD 0 (fun q:OrbitPlane=>Real.sin q.2) p=0 from sineCoord_first 1 0 p]
  simp

private theorem rho_y (p:OrbitPlane):
    orbD 1 F.rho p=Real.cos p.2*F.H p+Real.sin p.2*orbD 1 F.H p:=by
  unfold rho
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  rw [orbD_mul si F.H_smooth,show orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2 from sineCoord_first 1 1 p]

private theorem H_y (p:OrbitPlane):orbD 1 F.H p=F.H p*orbD 1 F.r p:=by
  change orbD 1 (sineExp 0 F.r) p=_
  rw [sineExp_first F.r_smooth,sineCoord_first 0 1]
  unfold H sineCoord
  simp
  ring

private theorem rho_xy (p:OrbitPlane):
    orbD 0 (orbD 1 F.rho) p=Real.cos p.2*orbD 0 F.H p+
      Real.sin p.2*orbD 0 (orbD 1 F.H) p:=by
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  have co:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.cos q.2):=cosineCoord_smooth 1
  rw [funext F.rho_y,orbD_add (co.mul F.H_smooth)
    (si.mul (orbD_smooth F.H_smooth 1)),
    orbD_mul co F.H_smooth,orbD_mul si (orbD_smooth F.H_smooth 1),
    show orbD 0 (fun q:OrbitPlane=>Real.cos q.2) p=0 from cosineCoord_first 1 0 p,
    show orbD 0 (fun q:OrbitPlane=>Real.sin q.2) p=0 from sineCoord_first 1 0 p]
  simp

/-- Literal equality of the extended constraint and the physical
Routhian differential on the open exterior. -/
theorem regularConstraint_eq_routhian (μ J:ℝ) {p:OrbitPlane}(hp:p∈Exterior):
    F.regularConstraint μ J p=
      routhianQuadraticDiffQ μ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p:=by
  have hs:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have hV:=F.axial_pos hp
  have uD (j:OrbitSlot):
      orbD j F.routhianTargetLog p=
        2*(orbD j F.a p+(if j=1 then Real.cos p.2/Real.sin p.2 else 0)):=by
    have H:=(((F.axial_smooth.differentiable (by simp) p).hasFDerivAt.log hV.ne').const_mul 2)
    change HasFDerivAt F.routhianTargetLog _ p at H
    have Hl:=((F.axial_smooth.differentiable (by simp) p).hasFDerivAt.log hV.ne')
    change HasFDerivAt F.logAxial _ p at Hl
    have E:orbD j F.routhianTargetLog p=2*orbD j F.logAxial p:=by
      unfold orbD
      rw [H.fderiv,Hl.fderiv]
      rfl
    rw [E,F.orbD_logAxial hp]
  have kD (j:OrbitSlot):
      orbD j F.conformalLogField p=orbD j F.a p+orbD j F.b p+
        (if j=1 then Real.cos p.2/Real.sin p.2 else 0):=by
    have H:=((F.axial_smooth.differentiable (by simp) p).hasFDerivAt.log hV.ne')
    change HasFDerivAt F.logAxial _ p at H
    have K:=H.add ((F.b_smooth.differentiable (by simp) p).hasFDerivAt)
    change HasFDerivAt F.conformalLogField _ p at K
    have E:orbD j F.conformalLogField p=orbD j F.logAxial p+orbD j F.b p:=by
      unfold orbD
      rw [K.fderiv,H.fderiv]
      rfl
    rw [E,F.orbD_logAxial hp]
    ring
  have expU:Real.exp (-(2*F.routhianTargetLog p))=(F.axial p)⁻¹^4:=by
    unfold routhianTargetLog logAxial
    rw [show -(2*(2*Real.log (F.axial p)))=-(4*Real.log (F.axial p)) by ring,
      Real.exp_neg]
    have H:=Real.exp_nat_mul (Real.log (F.axial p)) 4
    norm_num at H
    rw [H,Real.exp_log hV,inv_pow]
  have tx:orbD 0 (F.twist J) p=2*(F.axial p)^2*F.Bx p:=by
    rw [(F.twist_rates J p).1]
    unfold axial Bx sineExp sineCoord
    simp only [Fin.isValue,one_ne_zero,ite_false]
    rw [show -2*F.a p=-(2*F.a p) by ring,Real.exp_neg,show 2*F.a p=F.a p+F.a p by ring,Real.exp_add]
    field_simp [Real.exp_ne_zero _]
  have ty:orbD 1 (F.twist J) p=2*(F.axial p)^2*F.By J p:=by
    rw [(F.twist_rates J p).2]
    unfold axial By sineExp sineCoord
    simp only [Fin.isValue,one_ne_zero,ite_false]
    rw [show -2*F.a p=-(2*F.a p) by ring,Real.exp_neg,show 2*F.a p=F.a p+F.a p by ring,Real.exp_add]
    field_simp [Real.exp_ne_zero _]
  have dz (f:OrbitPlane→ℝ):
      dzConformal μ (fun q=>(f q:ℂ)) p=
        (1/2:ℂ)*((μ⁻¹*orbD 0 f p:ℝ)-Complex.I*(orbD 1 f p:ℝ)):=by
    rw [dzConformal_ofReal]
    push_cast
    rfl
  have dd:dzConformal μ (dzConformal μ (fun q=>(F.rho q:ℂ))) p=
      (1/4:ℂ)*((μ⁻¹^2*orbD 0 (orbD 0 F.rho) p-
        orbD 1 (orbD 1 F.rho) p:ℝ)-2*Complex.I*(μ⁻¹*orbD 0 (orbD 1 F.rho) p:ℝ)):=by
    rw [dz_dz_ofReal_eq μ (F.rho_smooth.contDiffAt.of_le (by simp))]
    rfl
  unfold routhianQuadraticDiffQ
  rw [dd,dz,dz,dz,dz,uD,uD,kD,kD,expU,tx,ty]
  norm_num only [Fin.isValue,zero_ne_one,ite_false,ite_true]
  have half : (1/2:ℂ)=((1/2:ℝ):ℂ):=by norm_num
  have quarter : (1/4:ℂ)=((1/4:ℝ):ℂ):=by norm_num
  rw [quarter,half]
  apply Complex.ext
  · simp only [regularConstraint,pow_two,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    norm_num
    unfold constraintRe4
    rw [F.rho_x,F.rho_y,F.H_y]
    unfold rho
    field_simp [hs,hV.ne']; ring
  · simp only [regularConstraint,pow_two,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    norm_num
    unfold constraintIm4
    rw [F.rho_xy,F.rho_x,F.rho_y]
    unfold rho
    field_simp [hs,hV.ne']; ring

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
