/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RegularConstraintPropagation
public import TruthMines.Results.KerrDeSitterUniqueness.CornerCorrectionMatrix
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import Mathlib.Tactic

/-! # The actual correction matrix in reflected rectangle coordinates

This is the corner matrix with the sine factors rather than local
linear distances. Both rows are divided by their vanishing factor
and the common positive (e^r). The resulting coefficients are
genuinely smooth and reflection-even on the whole periodic plane. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

variable (F:RegularTrialFields)

def correction00 (μ:ℝ)(p:OrbitPlane):ℝ:=
  (-μ⁻¹/4)*(Real.cos p.1+Real.sin p.1*orbD 0 F.r p)
def correction01 (μ:ℝ)(p:OrbitPlane):ℝ:=
  (μ⁻¹/2)*(Real.sin p.1*orbD 0 F.a p)
def correction10 (p:OrbitPlane):ℝ:=
  (1/4:ℝ)*(Real.cos p.2+Real.sin p.2*orbD 1 F.r p)
def correction11 (p:OrbitPlane):ℝ:=
  (-1/2:ℝ)*(Real.cos p.2+Real.sin p.2*orbD 1 F.a p)

def correctionDet (μ:ℝ)(p:OrbitPlane):ℝ:=
  F.correction00 μ p*F.correction11 p-F.correction01 μ p*F.correction10 p

theorem correctionCoefficients_signed (μ:ℝ):
    SignedPeriodic (F.correction00 μ) 1 1 ∧ SignedPeriodic (F.correction01 μ) 1 1 ∧
    SignedPeriodic F.correction10 1 1 ∧ SignedPeriodic F.correction11 1 1:=by
  have R:=SignedPeriodic.of_reflected F.r_smooth F.r_reflected
  have A:=SignedPeriodic.of_reflected F.a_smooth F.a_reflected
  have cosX:SignedPeriodic (fun p=>Real.cos p.1) 1 1:=cosY_signed.swap
  have Xr:SignedPeriodic (fun p=>Real.sin p.1*orbD 0 F.r p) 1 1:=by
    simpa using sinX_signed.mul R.derivX
  have Yr:SignedPeriodic (fun p=>Real.sin p.2*orbD 1 F.r p) 1 1:=by
    simpa using sinY_signed.mul R.derivY
  have Xa:SignedPeriodic (fun p=>Real.sin p.1*orbD 0 F.a p) 1 1:=by
    simpa using sinX_signed.mul A.derivX
  have Ya:SignedPeriodic (fun p=>Real.sin p.2*orbD 1 F.a p) 1 1:=by
    simpa using sinY_signed.mul A.derivY
  have M00:SignedPeriodic (F.correction00 μ) 1 1:=by
    change SignedPeriodic (fun p=>(-μ⁻¹/4)*(Real.cos p.1+Real.sin p.1*orbD 0 F.r p)) 1 1
    simpa only [one_mul] using (SignedPeriodic.const (-μ⁻¹/4)).mul (cosX.add Xr)
  have M01:SignedPeriodic (F.correction01 μ) 1 1:=by
    change SignedPeriodic (fun p=>(μ⁻¹/2)*(Real.sin p.1*orbD 0 F.a p)) 1 1
    simpa only [one_mul] using (SignedPeriodic.const (μ⁻¹/2)).mul Xa
  have M10:SignedPeriodic F.correction10 1 1:=by
    change SignedPeriodic (fun p=>(1/4:ℝ)*(Real.cos p.2+Real.sin p.2*orbD 1 F.r p)) 1 1
    simpa only [one_mul] using (SignedPeriodic.const (1/4:ℝ)).mul (cosY_signed.add Yr)
  have M11:SignedPeriodic F.correction11 1 1:=by
    change SignedPeriodic (fun p=>(-1/2:ℝ)*(Real.cos p.2+Real.sin p.2*orbD 1 F.a p)) 1 1
    simpa only [one_mul] using (SignedPeriodic.const (-1/2:ℝ)).mul (cosY_signed.add Ya)
  exact ⟨M00,M01,M10,M11⟩

theorem correctionDet_signed (μ:ℝ):SignedPeriodic (F.correctionDet μ) 1 1:=by
  obtain ⟨M00,M01,M10,M11⟩:=F.correctionCoefficients_signed μ
  change SignedPeriodic (fun p=>F.correction00 μ p*F.correction11 p-
    F.correction01 μ p*F.correction10 p) 1 1
  simpa only [one_mul] using (M00.mul M11).sub (M01.mul M10)

theorem correctionDet_corner (μ:ℝ)(i:Fin 4):
    F.correctionDet μ (cornerPoint i)=
      μ⁻¹*Real.cos (cornerPoint i).1*Real.cos (cornerPoint i).2/8:=by
  obtain ⟨hx,hy⟩:=cornerPoint_sines i
  simp [correctionDet,correction00,correction01,correction10,correction11,hx,hy]
  ring

theorem correctionDet_corner_ne {μ:ℝ}(hμ:μ≠0)(i:Fin 4):
    F.correctionDet μ (cornerPoint i)≠0:=by
  rw [F.correctionDet_corner]
  fin_cases i <;> simp [cornerPoint,hμ]

theorem correction00_smooth (μ:ℝ):ContDiff ℝ ∞ (F.correction00 μ):=
  contDiff_const.mul ((cosineCoord_smooth 0).add
    ((sineCoord_smooth 0).mul (orbD_smooth F.r_smooth 0)))
theorem correction01_smooth (μ:ℝ):ContDiff ℝ ∞ (F.correction01 μ):=
  contDiff_const.mul ((sineCoord_smooth 0).mul (orbD_smooth F.a_smooth 0))
theorem correction10_smooth:ContDiff ℝ ∞ F.correction10:=
  contDiff_const.mul ((cosineCoord_smooth 1).add
    ((sineCoord_smooth 1).mul (orbD_smooth F.r_smooth 1)))
theorem correction11_smooth:ContDiff ℝ ∞ F.correction11:=
  contDiff_const.mul ((cosineCoord_smooth 1).add
    ((sineCoord_smooth 1).mul (orbD_smooth F.a_smooth 1)))

private theorem rho_rates (p:OrbitPlane):
    orbD 0 F.rho p=Real.sin p.2*Real.exp (F.r p)*
      (Real.cos p.1+Real.sin p.1*orbD 0 F.r p) ∧
    orbD 1 F.rho p=Real.sin p.1*Real.exp (F.r p)*
      (Real.cos p.2+Real.sin p.2*orbD 1 F.r p):=by
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  have H : F.H=sineExp 0 F.r:=rfl
  unfold rho
  rw [orbD_mul si F.H_smooth,orbD_mul si F.H_smooth,
    show orbD 0 (fun q:OrbitPlane=>Real.sin q.2) p=0 from sineCoord_first 1 0 p,
    show orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2 from sineCoord_first 1 1 p,
    H,sineExp_first F.r_smooth 0 0,sineExp_first F.r_smooth 0 1,sineCoord_first 0 0,sineCoord_first 0 1]
  unfold sineExp sineCoord cosineCoord
  simp
  constructor <;> ring

/-- The two real rows are exactly the actual complex forcing in
the interior, after restoring the sine and exponential factors. -/
theorem constraintForcing_rows (μ:ℝ)(E G:OrbitPlane→ℝ)
    {p:OrbitPlane}(hp:p∈Exterior):
    (F.constraintForcing μ E G p).re=
      Real.sin p.2*Real.exp (F.r p)*(F.correction00 μ p*G p+F.correction01 μ p*E p) ∧
    (F.constraintForcing μ E G p).im=
      Real.sin p.1*Real.exp (F.r p)*(F.correction10 p*G p+F.correction11 p*E p):=by
  have dz (f:OrbitPlane→ℝ):
      dzConformal μ (fun q=>(f q:ℂ)) p=
        (1/2:ℂ)*((μ⁻¹*orbD 0 f p:ℝ)-Complex.I*(orbD 1 f p:ℝ)):=by
    rw [dzConformal_ofReal];push_cast;rfl
  have hs:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  unfold constraintForcing
  rw [dz,dz,F.orbD_logAxial hp,F.orbD_logAxial hp,(F.rho_rates p).1,(F.rho_rates p).2]
  have half:(1/2:ℂ)=((1/2:ℝ):ℂ):=by norm_num
  rw [half]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    correction00,correction01,correction10,correction11,rho,H]
  constructor <;> norm_num <;> field_simp [hs] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
