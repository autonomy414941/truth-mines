/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianNoether
public import TruthMines.Results.KerrDeSitterUniqueness.RegularTwistEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # The regular extension of the off-shell Virasoro constraint

The sine factors of the actual reflected fields cancel every
cotangent pole before taking boundary values. The formulas below are
the genuine real and imaginary components of four times the
Routhian quadratic differential. They vanish in the stated
components on the sides and at the corners of the fixed rectangle,
independently of the field equations. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

structure RegularTrialFields where
  r : OrbitPlane→ℝ
  a : OrbitPlane→ℝ
  b : OrbitPlane→ℝ
  W : OrbitPlane→ℝ
  r_smooth : ContDiff ℝ ∞ r
  a_smooth : ContDiff ℝ ∞ a
  b_smooth : ContDiff ℝ ∞ b
  W_smooth : ContDiff ℝ ∞ W
  r_reflected : IsReflectedEven2D r
  a_reflected : IsReflectedEven2D a
  b_reflected : IsReflectedEven2D b
  W_reflected : IsReflectedEven2D W

namespace RegularTrialFields

variable (F:RegularTrialFields)

def H (p:OrbitPlane):ℝ:=Real.sin p.1*Real.exp (F.r p)
def rho (p:OrbitPlane):ℝ:=Real.sin p.2*F.H p
def axial (p:OrbitPlane):ℝ:=sineExp 1 F.a p
def lapse (p:OrbitPlane):ℝ:=sineExp 0 (fun q=>F.r q-F.a q) p
def twist (J:ℝ) (p:OrbitPlane):ℝ:=referenceTwist J p+(Real.sin p.2)^4*F.W p
def Bx (p:OrbitPlane):ℝ:=(1/2:ℝ)*Real.exp (-2*F.a p)*(Real.sin p.2)^2*orbD 0 F.W p
def By (J:ℝ) (p:OrbitPlane):ℝ:=(1/2:ℝ)*Real.exp (-2*F.a p)*Real.sin p.2*twistRegularPolar J F.W p

theorem H_smooth:ContDiff ℝ ∞ F.H:=
  (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_exp.comp F.r_smooth)
theorem rho_smooth:ContDiff ℝ ∞ F.rho:=
  (Real.contDiff_sin.comp contDiff_snd).mul F.H_smooth
theorem rho_eq_product : F.rho=fun p=>F.lapse p*F.axial p:=by
  funext p
  unfold rho H lapse axial sineExp sineCoord
  norm_num
  rw [Real.exp_sub]
  field_simp [Real.exp_ne_zero _]

theorem Bx_smooth:ContDiff ℝ ∞ F.Bx:=by
  unfold Bx
  exact ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul F.a_smooth))).mul
    ((sineCoord_smooth 1).pow 2)).mul (orbD_smooth F.W_smooth 0)
theorem By_smooth (J:ℝ):ContDiff ℝ ∞ (F.By J):=by
  unfold By
  exact ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul F.a_smooth))).mul
    (sineCoord_smooth 1)).mul (regularTwist_polar_smooth J F.W_smooth)

def constraintRe4 (μ J:ℝ) (p:OrbitPlane):ℝ:=
  μ⁻¹^2*orbD 0 (orbD 0 F.rho) p-orbD 1 (orbD 1 F.rho) p-
    2*μ⁻¹^2*orbD 0 F.rho p*(orbD 0 F.a p+orbD 0 F.b p)+
    2*orbD 1 F.rho p*(orbD 1 F.a p+orbD 1 F.b p)+
    2*F.rho p*(μ⁻¹^2*(orbD 0 F.a p)^2-(orbD 1 F.a p)^2)+
    2*F.H p*Real.cos p.2*(orbD 1 F.r p-2*orbD 1 F.a p)+
    2*F.rho p*(μ⁻¹^2*(F.Bx p)^2-(F.By J p)^2)

def constraintIm4 (μ J:ℝ) (p:OrbitPlane):ℝ:=
  -2*μ⁻¹*(Real.sin p.2*orbD 0 (orbD 1 F.H) p-
    orbD 0 F.rho p*(orbD 1 F.a p+orbD 1 F.b p)-
    orbD 1 F.rho p*(orbD 0 F.a p+orbD 0 F.b p)+
    2*F.rho p*(orbD 0 F.a p*orbD 1 F.a p+F.Bx p*F.By J p)+
    2*F.H p*Real.cos p.2*orbD 0 F.a p)

def regularConstraint (μ J:ℝ) (p:OrbitPlane):ℂ:=
  (F.constraintRe4 μ J p/4:ℝ)+Complex.I*(F.constraintIm4 μ J p/4:ℝ)

theorem regularConstraint_smooth (μ J:ℝ):ContDiff ℝ ∞ (F.regularConstraint μ J):=by
  have Hs:=F.H_smooth
  have ρs:=F.rho_smooth
  have ρx:=orbD_smooth ρs 0
  have ρy:=orbD_smooth ρs 1
  have ρxx:=orbD_smooth ρx 0
  have ρyy:=orbD_smooth ρy 1
  have Hxy:=orbD_smooth (orbD_smooth Hs 1) 0
  have ax:=orbD_smooth F.a_smooth 0
  have ay:=orbD_smooth F.a_smooth 1
  have bx:=orbD_smooth F.b_smooth 0
  have byy:=orbD_smooth F.b_smooth 1
  have ry:=orbD_smooth F.r_smooth 1
  have Bx:=F.Bx_smooth
  have By:=F.By_smooth J
  have Re:ContDiff ℝ ∞ (F.constraintRe4 μ J):=by
    unfold constraintRe4
    exact ((((((contDiff_const.mul ρxx).sub ρyy).sub
      ((contDiff_const.mul ρx).mul (ax.add bx))).add
      ((contDiff_const.mul ρy).mul (ay.add byy))).add
      ((contDiff_const.mul ρs).mul ((contDiff_const.mul (ax.pow 2)).sub (ay.pow 2)))).add
      (((contDiff_const.mul Hs).mul (Real.contDiff_cos.comp contDiff_snd)).mul
        (ry.sub (contDiff_const.mul ay)))).add
      ((contDiff_const.mul ρs).mul ((contDiff_const.mul (Bx.pow 2)).sub (By.pow 2)))
  have Im:ContDiff ℝ ∞ (F.constraintIm4 μ J):=by
    unfold constraintIm4
    exact contDiff_const.mul ((((((sineCoord_smooth 1).mul Hxy).sub
      (ρx.mul (ay.add byy))).sub (ρy.mul (ax.add bx))).add
      ((contDiff_const.mul ρs).mul ((ax.mul ay).add (Bx.mul By)))).add
      (((contDiff_const.mul Hs).mul (Real.contDiff_cos.comp contDiff_snd)).mul ax))
  unfold regularConstraint
  exact (Complex.ofRealCLM.contDiff.comp (Re.div_const _)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Im.div_const _)))

private theorem H_signed:SignedPeriodic F.H (-1) 1:=by
  have exp_ref:IsReflectedEven2D (fun p=>Real.exp (F.r p)):=by
    intro x y
    obtain ⟨a,b,c,d⟩:=F.r_reflected x y
    dsimp only
    rw [a,b,c,d]
    exact ⟨rfl,rfl,rfl,rfl⟩
  change SignedPeriodic (fun p=>Real.sin p.1*Real.exp (F.r p)) (-1) 1
  simpa only [mul_one,one_mul,Function.comp_apply] using sinX_signed.mul
    (SignedPeriodic.of_reflected (Real.contDiff_exp.comp F.r_smooth) exp_ref)

private theorem rho_signed:SignedPeriodic F.rho (-1) (-1):=by
  change SignedPeriodic (fun p=>Real.sin p.2*F.H p) (-1) (-1)
  simpa only [one_mul,mul_one] using sinY_signed.mul F.H_signed

theorem constraint_re_horizon (μ J:ℝ) {p:OrbitPlane}(hp:Real.sin p.1=0):
    F.constraintRe4 μ J p=0:=by
  have r0:=F.rho_signed.oddX_zero hp
  have rxx:orbD 0 (orbD 0 F.rho) p=0:=by
    have H:SignedPeriodic (orbD 0 (orbD 0 F.rho)) (-1) (-1):=by
      simpa only [neg_neg] using F.rho_signed.derivX.derivX
    exact H.oddX_zero hp
  have ryy:orbD 1 (orbD 1 F.rho) p=0:=F.rho_signed.derivY.derivY.oddX_zero hp
  have ry:orbD 1 F.rho p=0:=F.rho_signed.derivY.oddX_zero hp
  have h0:=F.H_signed.oddX_zero hp
  have ax:=reflected_derivativeX_zero F.a_smooth F.a_reflected hp
  have bx:=reflected_derivativeX_zero F.b_smooth F.b_reflected hp
  simp [constraintRe4,r0,rxx,ryy,ry,h0,ax,bx]

theorem constraint_re_axis (μ J:ℝ) {p:OrbitPlane}(hp:Real.sin p.2=0):
    F.constraintRe4 μ J p=0:=by
  have r0:=F.rho_signed.oddY_zero hp
  have rxx:=F.rho_signed.derivX.derivX.oddY_zero hp
  have ryy:orbD 1 (orbD 1 F.rho) p=0:=by
    have H:SignedPeriodic (orbD 1 (orbD 1 F.rho)) (-1) (-1):=by
      simpa only [neg_neg] using F.rho_signed.derivY.derivY
    exact H.oddY_zero hp
  have rx:=F.rho_signed.derivX.oddY_zero hp
  have ay:=reflected_derivativeY_zero F.a_smooth F.a_reflected hp
  have byy:=reflected_derivativeY_zero F.b_smooth F.b_reflected hp
  have ry:=reflected_derivativeY_zero F.r_smooth F.r_reflected hp
  simp [constraintRe4,r0,rxx,ryy,rx,ay,byy,ry]

theorem constraint_im_corner (μ J:ℝ) {p:OrbitPlane}
    (hx:Real.sin p.1=0)(hy:Real.sin p.2=0):F.constraintIm4 μ J p=0:=by
  have r0:=F.rho_signed.oddX_zero hx
  have rx:=F.rho_signed.derivX.oddY_zero hy
  have ry:=F.rho_signed.derivY.oddX_zero hx
  have h0:=F.H_signed.oddX_zero hx
  simp [constraintIm4,r0,rx,ry,h0,hy]

theorem regularConstraint_corner (μ J:ℝ) {p:OrbitPlane}
    (hx:Real.sin p.1=0)(hy:Real.sin p.2=0):F.regularConstraint μ J p=0:=by
  simp [regularConstraint,F.constraint_re_horizon μ J hx,F.constraint_im_corner μ J hx hy]

theorem regularConstraint_re_boundary (μ J:ℝ) {p:OrbitPlane}
    (hp:p∈closedOrbitRect2)(hn:p∉Exterior):(F.regularConstraint μ J p).re=0:=by
  have E:Real.sin p.1=0∨Real.sin p.2=0:=by
    by_contra! h
    refine hn ⟨⟨lt_of_le_of_ne hp.1.1 (fun e=>h.1 (by rw [←e,Real.sin_zero])),
      lt_of_le_of_ne hp.1.2 (fun e=>h.1 (by rw [e,Real.sin_pi]))⟩,
      ⟨lt_of_le_of_ne hp.2.1 (fun e=>h.2 (by rw [←e,Real.sin_zero])),
      lt_of_le_of_ne hp.2.2 (fun e=>h.2 (by rw [e,Real.sin_pi]))⟩⟩
  rcases E with h|h
  · simp [regularConstraint,Complex.mul_re,F.constraint_re_horizon μ J h]
  · simp [regularConstraint,Complex.mul_re,F.constraint_re_axis μ J h]

end RegularTrialFields
end TruthMines.Results.KerrDeSitterUniqueness
