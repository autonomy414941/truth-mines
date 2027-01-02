/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFamilyAxisRates
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMovingResidualTransportRates
import Mathlib.Tactic

/-! # Genuine joint constraint and its time jet

The regularized holomorphic constraint has a joint smooth extension
even at the axes and corners. Differentiating the true slice values
preserves the real boundary and corner identities. The varying modulus
in each Wirtinger operator contributes the derivative of the horizontal
weight, which vanishes when the background being differentiated is zero.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily

variable (F : JointRegularFamily)

/-- The true regular constraint evaluated in the undilated family coordinate. -/
def rawConstraint (hrefl : F.ReflectedFamily) (μ₀ J : ℝ) (z : JointPoint) : ℂ :=
  (F.rawTrial hrefl z.1).regularConstraint (μ₀/F.scale z.1) J z.2

private def orbJ (i : Fin 2) (f : JointPoint → ℝ) : JointPoint → ℝ :=
  jointDir (jointSpace 1 i) f

private theorem orbJ_smooth (i : Fin 2) {f : JointPoint → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (orbJ i f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

private theorem orbJ_slice (i : Fin 2) {f : JointPoint → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    orbD i (fun q => f (t,q)) = fun q => orbJ i f (t,q) := by
  funext q
  have H := jointSlice_space_eq 1 i (hf.differentiable (by simp) (t,q))
  fin_cases i
  · change d 1 0 (fun q=>f (t,q)) q = jointDir (jointSpace 1 0) f (t,q) at H
    rw [d0,inv_one,one_mul] at H
    exact H
  · exact H

private def jointH (z : JointPoint) : ℝ := Real.sin z.2.1 * Real.exp (F.r z)
private def jointRho (z : JointPoint) : ℝ := Real.sin z.2.2 * F.jointH z
private def jointBx (z : JointPoint) : ℝ :=
  (1/2:ℝ)*Real.exp (-2*F.a z)*(Real.sin z.2.2)^2*orbJ 0 F.W z
private def jointBy (J : ℝ) (z : JointPoint) : ℝ :=
  (1/2:ℝ)*Real.exp (-2*F.a z)*Real.sin z.2.2*
    (6*J+4*Real.cos z.2.2*F.W z+Real.sin z.2.2*orbJ 1 F.W z)

private theorem jointH_smooth : ContDiff ℝ ∞ F.jointH :=
  (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).mul (Real.contDiff_exp.comp F.r_smooth)
private theorem jointRho_smooth : ContDiff ℝ ∞ F.jointRho :=
  (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).mul F.jointH_smooth
private theorem jointBx_smooth : ContDiff ℝ ∞ F.jointBx :=
  ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul F.a_smooth))).mul
    ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).pow 2)).mul (orbJ_smooth 0 F.W_smooth)
private theorem jointBy_smooth (J : ℝ) : ContDiff ℝ ∞ (F.jointBy J) :=
  ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul F.a_smooth))).mul
    (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd))).mul
    ((contDiff_const.add ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd))).mul
      F.W_smooth)).add ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).mul (orbJ_smooth 1 F.W_smooth)))

private def invModulus (μ₀ : ℝ) (z : JointPoint) : ℝ := F.scale z.1 * μ₀⁻¹
private theorem invModulus_smooth (μ₀ : ℝ) : ContDiff ℝ ∞ (F.invModulus μ₀) :=
  (F.scale_smooth.comp contDiff_fst).mul contDiff_const
private theorem invModulus_eq (μ₀ : ℝ) (z : JointPoint) :
    (μ₀/F.scale z.1)⁻¹ = F.invModulus μ₀ z := by simp [invModulus,div_eq_mul_inv,mul_comm]

private def jointRe4 (μ₀ J : ℝ) (z : JointPoint) : ℝ :=
  (F.invModulus μ₀ z)^2*orbJ 0 (orbJ 0 F.jointRho) z-orbJ 1 (orbJ 1 F.jointRho) z-
    2*(F.invModulus μ₀ z)^2*orbJ 0 F.jointRho z*(orbJ 0 F.a z+orbJ 0 F.b z)+
    2*orbJ 1 F.jointRho z*(orbJ 1 F.a z+orbJ 1 F.b z)+
    2*F.jointRho z*((F.invModulus μ₀ z)^2*(orbJ 0 F.a z)^2-(orbJ 1 F.a z)^2)+
    2*F.jointH z*Real.cos z.2.2*(orbJ 1 F.r z-2*orbJ 1 F.a z)+
    2*F.jointRho z*((F.invModulus μ₀ z)^2*(F.jointBx z)^2-(F.jointBy J z)^2)

private def jointIm4 (μ₀ J : ℝ) (z : JointPoint) : ℝ :=
  -2*F.invModulus μ₀ z*(Real.sin z.2.2*orbJ 0 (orbJ 1 F.jointH) z-
    orbJ 0 F.jointRho z*(orbJ 1 F.a z+orbJ 1 F.b z)-
    orbJ 1 F.jointRho z*(orbJ 0 F.a z+orbJ 0 F.b z)+
    2*F.jointRho z*(orbJ 0 F.a z*orbJ 1 F.a z+F.jointBx z*F.jointBy J z)+
    2*F.jointH z*Real.cos z.2.2*orbJ 0 F.a z)

private theorem rawConstraint_formula (hrefl : F.ReflectedFamily) (μ₀ J : ℝ) :
    F.rawConstraint hrefl μ₀ J = fun z => (F.jointRe4 μ₀ J z/4:ℝ)+I*(F.jointIm4 μ₀ J z/4:ℝ) := by
  funext z
  rcases z with ⟨t,p⟩
  let T := F.rawTrial hrefl t
  have hH : T.H = fun q => F.jointH (t,q) := rfl
  have hρ : T.rho = fun q => F.jointRho (t,q) := rfl
  have hr : T.r = fun q => F.r (t,q) := rfl
  have ha : T.a = fun q => F.a (t,q) := rfl
  have hb : T.b = fun q => F.b (t,q) := rfl
  have hW : T.W = fun q => F.W (t,q) := rfl
  have hBx : T.Bx = fun q => F.jointBx (t,q) := by
    unfold RegularTrialFields.Bx jointBx
    rw [hW,orbJ_slice 0 F.W_smooth t]
    rfl
  have hBy : T.By J = fun q => F.jointBy J (t,q) := by
    unfold RegularTrialFields.By twistRegularPolar jointBy
    rw [hW,orbJ_slice 1 F.W_smooth t]
    rfl
  change T.regularConstraint (μ₀/F.scale t) J p = _
  unfold RegularTrialFields.regularConstraint RegularTrialFields.constraintRe4 RegularTrialFields.constraintIm4
  rw [F.invModulus_eq μ₀ (t,p)]
  simp only [hH,hρ,hr,ha,hb,hBx,hBy]
  rw [orbJ_slice 0 F.jointRho_smooth t,orbJ_slice 1 F.jointRho_smooth t,
    orbJ_slice 0 (orbJ_smooth 0 F.jointRho_smooth) t,
    orbJ_slice 1 (orbJ_smooth 1 F.jointRho_smooth) t,
    orbJ_slice 1 F.jointH_smooth t,orbJ_slice 0 (orbJ_smooth 1 F.jointH_smooth) t]
  rw [orbJ_slice 0 F.a_smooth t,orbJ_slice 1 F.a_smooth t,
    orbJ_slice 0 F.b_smooth t,orbJ_slice 1 F.b_smooth t,orbJ_slice 1 F.r_smooth t]
  rfl

private theorem jointRe4_smooth (μ₀ J : ℝ) : ContDiff ℝ ∞ (F.jointRe4 μ₀ J) := by
  have M := (F.invModulus_smooth μ₀).pow 2
  have H := F.jointH_smooth
  have R := F.jointRho_smooth
  have RX := orbJ_smooth 0 R
  have RY := orbJ_smooth 1 R
  have A0 := orbJ_smooth 0 F.a_smooth
  have A1 := orbJ_smooth 1 F.a_smooth
  have B0 := orbJ_smooth 0 F.b_smooth
  have B1 := orbJ_smooth 1 F.b_smooth
  have R1 := orbJ_smooth 1 F.r_smooth
  have X := F.jointBx_smooth
  have Y := F.jointBy_smooth J
  unfold jointRe4
  exact ((((((M.mul (orbJ_smooth 0 RX)).sub (orbJ_smooth 1 RY)).sub
      (((contDiff_const.mul M).mul RX).mul (A0.add B0))).add
      ((contDiff_const.mul RY).mul (A1.add B1))).add
      ((contDiff_const.mul R).mul ((M.mul (A0.pow 2)).sub (A1.pow 2)))).add
      (((contDiff_const.mul H).mul (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd))).mul
        (R1.sub (contDiff_const.mul A1)))).add
      ((contDiff_const.mul R).mul ((M.mul (X.pow 2)).sub (Y.pow 2)))

private theorem jointIm4_smooth (μ₀ J : ℝ) : ContDiff ℝ ∞ (F.jointIm4 μ₀ J) := by
  have H := F.jointH_smooth
  have R := F.jointRho_smooth
  have RX := orbJ_smooth 0 R
  have RY := orbJ_smooth 1 R
  have A0 := orbJ_smooth 0 F.a_smooth
  have A1 := orbJ_smooth 1 F.a_smooth
  have B0 := orbJ_smooth 0 F.b_smooth
  have B1 := orbJ_smooth 1 F.b_smooth
  have X := F.jointBx_smooth
  have Y := F.jointBy_smooth J
  unfold jointIm4
  have P := (((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).mul
      (orbJ_smooth 0 (orbJ_smooth 1 H))).sub
      (RX.mul (A1.add B1))).sub (RY.mul (A0.add B0))
  have C2 : ContDiff ℝ ∞ (fun _ : JointPoint => (2:ℝ)) := contDiff_const
  have Q := P.add ((C2.mul R).mul ((A0.mul A1).add (X.mul Y)))
  exact (contDiff_const.mul (F.invModulus_smooth μ₀)).mul
    (Q.add (((contDiff_const.mul H).mul (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd))).mul A0))

theorem rawConstraint_smooth (hrefl : F.ReflectedFamily) (μ₀ J : ℝ) :
    ContDiff ℝ ∞ (F.rawConstraint hrefl μ₀ J) := by
  rw [F.rawConstraint_formula hrefl μ₀ J]
  exact (Complex.ofRealCLM.contDiff.comp ((F.jointRe4_smooth μ₀ J).div_const _)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((F.jointIm4_smooth μ₀ J).div_const _)))

/-- The real parameter derivative of a joint complex field, through its
real and imaginary parts. -/
def complexParameterRate (g : JointPoint → ℂ) (t : ℝ) (p : OrbitPlane) : ℂ :=
  (parameterRate (fun z => (g z).re) t p : ℂ) +
    I*(parameterRate (fun z => (g z).im) t p : ℂ)

theorem complexParameterRate_re (g : JointPoint → ℂ) (t : ℝ) (p : OrbitPlane) :
    (complexParameterRate g t p).re = parameterRate (fun z => (g z).re) t p := by
  simp [complexParameterRate,Complex.mul_re]
theorem complexParameterRate_im (g : JointPoint → ℂ) (t : ℝ) (p : OrbitPlane) :
    (complexParameterRate g t p).im = parameterRate (fun z => (g z).im) t p := by
  simp [complexParameterRate,Complex.mul_im]

theorem complexParameterRate_hasDerivAt {g : JointPoint → ℂ} {t : ℝ} {p : OrbitPlane}
    (hr : DifferentiableAt ℝ (fun z => (g z).re) (t,p))
    (hi : DifferentiableAt ℝ (fun z => (g z).im) (t,p)) :
    HasDerivAt (fun s => g (s,p)) (complexParameterRate g t p) t := by
  have H := (jointSlice_time_rate hr).ofReal_comp.add ((jointSlice_time_rate hi).ofReal_comp.const_mul I)
  have HH : HasDerivAt (fun s=>((g (s,p)).re:ℂ)+I*((g (s,p)).im:ℂ))
      (complexParameterRate g t p) t := H
  exact HH.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    (Complex.re_add_im (g (s,p))).symm.trans (by ring))

theorem complexParameterRate_smooth {g : JointPoint → ℂ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    ContDiff ℝ ∞ (complexParameterRate g t) :=
  (Complex.ofRealCLM.contDiff.comp (parameterRate_globalSmooth (Complex.reCLM.contDiff.comp hg) t)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (parameterRate_globalSmooth (Complex.imCLM.contDiff.comp hg) t)))

/-- Actual linearized constraint, including its smooth extension to all corners. -/
def constraintRate (hrefl : F.ReflectedFamily) (μ₀ J t : ℝ) : OrbitPlane → ℂ :=
  complexParameterRate (F.rawConstraint hrefl μ₀ J) t

theorem constraintRate_smooth (hrefl : F.ReflectedFamily) (μ₀ J t : ℝ) :
    ContDiff ℝ ∞ (F.constraintRate hrefl μ₀ J t) :=
  complexParameterRate_smooth (F.rawConstraint_smooth hrefl μ₀ J) t

theorem constraintRate_hasDerivAt (hrefl : F.ReflectedFamily) (μ₀ J t : ℝ) (p : OrbitPlane) :
    HasDerivAt (fun s => F.rawConstraint hrefl μ₀ J (s,p)) (F.constraintRate hrefl μ₀ J t p) t :=
  complexParameterRate_hasDerivAt
    ((Complex.reCLM.contDiff.comp (F.rawConstraint_smooth hrefl μ₀ J)).differentiable (by simp) (t,p))
    ((Complex.imCLM.contDiff.comp (F.rawConstraint_smooth hrefl μ₀ J)).differentiable (by simp) (t,p))

theorem constraintRate_boundary (hrefl : F.ReflectedFamily) (μ₀ J t : ℝ)
    {p : OrbitPlane} (hp : p ∈ closedOrbitRect2) (he : p ∉ Exterior) :
    (F.constraintRate hrefl μ₀ J t p).re = 0 := by
  have H := jointSlice_time_rate
    ((Complex.reCLM.contDiff.comp (F.rawConstraint_smooth hrefl μ₀ J)).differentiable (by simp) (t,p))
  have Z : HasDerivAt (fun s => (F.rawConstraint hrefl μ₀ J (s,p)).re) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s =>
      (F.rawTrial hrefl s).regularConstraint_re_boundary (μ₀/F.scale s) J hp he)
  unfold constraintRate
  rw [complexParameterRate_re]
  exact H.unique Z

theorem constraintRate_corner (hrefl : F.ReflectedFamily) (μ₀ J t : ℝ) (i : Fin 4) :
    F.constraintRate hrefl μ₀ J t (RegularTrialFields.cornerPoint i) = 0 := by
  have H := F.constraintRate_hasDerivAt hrefl μ₀ J t (RegularTrialFields.cornerPoint i)
  have Z : HasDerivAt (fun s => F.rawConstraint hrefl μ₀ J (s,RegularTrialFields.cornerPoint i)) 0 t :=
    (hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun s =>
      (F.rawTrial hrefl s).regularConstraint_corner (μ₀/F.scale s) J
        (RegularTrialFields.cornerPoint_sines i).1 (RegularTrialFields.cornerPoint_sines i).2)
  exact H.unique Z

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily
