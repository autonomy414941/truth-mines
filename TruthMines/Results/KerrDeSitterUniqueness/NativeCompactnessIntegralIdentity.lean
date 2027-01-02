/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularRouthian
public import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The integrated regular area equation

This is the exact weighted identity on the normalized orbit
rectangle, before any lower bound on its conformal modulus.
The literal twist energy has a smooth regular representation
including its values at the polar axes. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

variable (S : Space) (T : GlobalTwist S)

def compactnessTwistX (p : OrbitPlane) : ℝ :=
  S.μ⁻¹*(nativeRegularFields S T).Bx p

def compactnessTwistY (p : OrbitPlane) : ℝ :=
  (nativeRegularFields S T).By T.J p

theorem compactnessTwistX_smooth : ContDiff ℝ ∞ (compactnessTwistX S T) :=
  contDiff_const.mul (nativeRegularFields S T).Bx_smooth

theorem compactnessTwistY_smooth : ContDiff ℝ ∞ (compactnessTwistY S T) :=
  (nativeRegularFields S T).By_smooth T.J

theorem compactness_twist_rates (p : OrbitPlane) :
    orbD 0 T.Y p=2*S.V p^2*(S.μ*compactnessTwistX S T p) ∧
    orbD 1 T.Y p=2*S.V p^2*compactnessTwistY S T p := by
  let F := nativeRegularFields S T
  have h : Real.exp (-2*F.a p)*Real.exp (F.a p)^2=1 := by
    rw [show -2*F.a p=-(F.a p+F.a p) by ring,Real.exp_neg,Real.exp_add]
    field_simp [Real.exp_ne_zero _]
  rw [←nativeRegularFields_twist S T,←nativeRegularFields_axial S T]
  change orbD 0 (F.twist T.J) p=2*F.axial p^2*(S.μ*compactnessTwistX S T p) ∧
    orbD 1 (F.twist T.J) p=2*F.axial p^2*compactnessTwistY S T p
  rw [(F.twist_rates T.J p).1,(F.twist_rates T.J p).2]
  change _=2*F.axial p^2*(S.μ*(S.μ⁻¹*F.Bx p)) ∧ _=2*F.axial p^2*F.By T.J p
  unfold RegularTrialFields.axial RegularTrialFields.Bx RegularTrialFields.By sineExp sineCoord
  simp only [Fin.isValue,one_ne_zero,ite_false]
  constructor
  · field_simp [S.μ_pos.ne']
    linear_combination (norm:=ring) (-Real.sin p.2^4*orbD 0 F.W p)*h
  · linear_combination (norm:=ring) (-Real.sin p.2^3*twistRegularPolar T.J F.W p)*h

theorem compactness_twist_energy (p : OrbitPlane) :
    twistEnergy S T p=(compactnessTwistX S T p)^2+(compactnessTwistY S T p)^2 := by
  by_cases h : Real.sin p.2=0
  · have v : S.V p=0 := by simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,h]
    simp [twistEnergy,v,compactnessTwistX,compactnessTwistY,RegularTrialFields.Bx,RegularTrialFields.By,h]
  · have v : S.V p≠0 := mul_ne_zero h (vProfile_pos S p).ne'
    change (S.μ⁻¹^2*(orbD 0 T.Y p*orbD 0 T.Y p)+orbD 1 T.Y p*orbD 1 T.Y p)/(4*S.V p^4)=_
    rw [(compactness_twist_rates S T p).1,(compactness_twist_rates S T p).2]
    field_simp [v,S.μ_pos.ne']
    ring

def compactnessEnergy (p : OrbitPlane) : ℝ :=
  conformalDot S.μ (regularLogV S) (regularLogV S) p+twistEnergy S T p+
    S.Λ*Real.exp (2*S.a p)

theorem compactnessEnergy_eq (p : OrbitPlane) :
    compactnessEnergy S T p=
      S.μ⁻¹^2*(orbD 0 (regularLogV S) p)^2+(orbD 1 (regularLogV S) p)^2+
        (compactnessTwistX S T p)^2+(compactnessTwistY S T p)^2+S.Λ*Real.exp (2*S.a p) := by
  rw [compactnessEnergy,compactness_twist_energy]
  unfold conformalDot
  simp only [show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
  ring

theorem compactnessEnergy_smooth : ContDiff ℝ ∞ (compactnessEnergy S T) := by
  rw [funext (compactnessEnergy_eq S T)]
  exact ((((contDiff_const.mul ((orbD_smooth (regularLogV_smooth S) 0).pow 2)).add
    ((orbD_smooth (regularLogV_smooth S) 1).pow 2)).add
    ((compactnessTwistX_smooth S T).pow 2)).add ((compactnessTwistY_smooth S T).pow 2)).add
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul S.a_smooth)))

theorem compactnessEnergy_nonneg (p : OrbitPlane) : 0≤compactnessEnergy S T p := by
  rw [compactnessEnergy_eq]
  have h := S.Λ_pos
  positivity

theorem compactness_axis_values {x : ℝ} (hx : x∈Icc (0:ℝ) Real.pi) :
    regularLogV S (x,0)=S.a (x,0) ∧ regularLogV S (x,Real.pi)=S.a (x,Real.pi) := by
  obtain ⟨h0,hπ⟩ := S.strut_free_axes x hx
  unfold regularLogV
  rw [h0,hπ,Real.log_exp,Real.log_exp]
  exact ⟨rfl,rfl⟩

private theorem integralRect_continuous {f : OrbitPlane→ℝ} (hf : Continuous f) :
    IntegrableOn f closedOrbitRect2 volume :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem compactness_weight_mass :
    (∫ p in closedOrbitRect2, Real.sin p.2)=2*Real.pi := by
  have H := integralRect_continuous (Real.continuous_sin.comp continuous_snd)
  change IntegrableOn (fun p:OrbitPlane=>Real.sin p.2) closedOrbitRect2 volume at H
  unfold closedOrbitRect2 at H ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at H ⊢
  rw [setIntegral_prod _ H, integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le]
  have I : (∫ y in Icc (0:ℝ) Real.pi, Real.sin y) = 2 := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le,integral_sin]
    norm_num
  simp only [I,intervalIntegral.integral_const]
  simp
  ring

/-- The normalized pointwise flux identity and its actual polar boundary
values. Both the global integral and the local radial flux use this
same smooth identity on the closed physical rectangle. -/
theorem compactness_divFlux_on_rect :
    let v := regularLogV S
    let w := S.a
    let g := fun p : OrbitPlane=>v p+w p
    let X := fun p : OrbitPlane=>S.μ⁻¹^2*Real.sin p.2*orbD 0 g p
    let Y := fun p : OrbitPlane=>Real.sin p.2*orbD 1 g p+Real.cos p.2*(v p-w p)
    (∀p : OrbitPlane, orbD 0 X p=S.μ⁻¹^2*Real.sin p.2*orbD 0 (orbD 0 g) p) ∧
    EqOn (fun p : OrbitPlane=>orbD 0 X p+orbD 1 Y p)
      (fun p : OrbitPlane=>Real.sin p.2*(1-compactnessEnergy S T p+w p-v p)) closedOrbitRect2 ∧
    (∀x∈Icc (0:ℝ) Real.pi,Y (x,0)=0∧Y (x,Real.pi)=0) := by
  let v := regularLogV S
  let w := S.a
  let g := fun p=>v p+w p
  have vs := regularLogV_smooth S
  have ws := S.a_smooth
  have gs : ContDiff ℝ ∞ g := vs.add ws
  let X := fun p=>S.μ⁻¹^2*Real.sin p.2*orbD 0 g p
  let Y := fun p=>Real.sin p.2*orbD 1 g p+Real.cos p.2*(v p-w p)
  have si : ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.2) := sineCoord_smooth 1
  have co : ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.cos p.2) := cosineCoord_smooth 1
  have Xs : ContDiff ℝ ∞ X := (contDiff_const.mul si).mul (orbD_smooth gs 0)
  have Ys : ContDiff ℝ ∞ Y := (si.mul (orbD_smooth gs 1)).add (co.mul (vs.sub ws))
  have xd (p : OrbitPlane) : orbD 0 X p=S.μ⁻¹^2*Real.sin p.2*orbD 0 (orbD 0 g) p := by
    unfold X
    rw [orbD_mul (contDiff_const.mul si) (orbD_smooth gs 0),orbD_mul contDiff_const si]
    have h : orbD 0 (fun p:OrbitPlane=>Real.sin p.2) p=0 := sineCoord_first 1 0 p
    rw [h,show orbD 0 (fun _ : OrbitPlane=>S.μ⁻¹^2) p=0 by simp [orbD] ]
    simp
  have yd (p : OrbitPlane) : orbD 1 Y p=
      Real.sin p.2*orbD 1 (orbD 1 g) p+2*Real.cos p.2*orbD 1 v p+
        Real.sin p.2*(w p-v p) := by
    unfold Y
    rw [orbD_add (si.mul (orbD_smooth gs 1)) (co.mul (vs.sub ws)),orbD_mul si (orbD_smooth gs 1),
      orbD_mul co (vs.sub ws),orbD_sub vs ws]
    rw [show orbD 1 (fun p:OrbitPlane=>Real.sin p.2) p=Real.cos p.2 from sineCoord_first 1 1 p,
      show orbD 1 (fun p:OrbitPlane=>Real.cos p.2) p= -Real.sin p.2 from cosineCoord_first 1 1 p]
    rw [show orbD 1 g p=orbD 1 v p+orbD 1 w p from orbD_add vs ws p 1]
    ring
  have E : EqOn (fun p=>orbD 0 X p+orbD 1 Y p)
      (fun p=>Real.sin p.2*(1-compactnessEnergy S T p+w p-v p)) Exterior := by
    intro p hp
    have sny := (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
    have H := (regular_lapse_equations S T hp).2.2
    change regularAreaResidual S T p=0 at H
    have d (i : OrbitSlot) : orbD i (orbD i g) p=orbD i (orbD i v) p+orbD i (orbD i w) p := by
      rw [show orbD i g=(fun q=>orbD i v q+orbD i w q) from funext fun q=>orbD_add vs ws q i]
      exact orbD_add (orbD_smooth vs i) (orbD_smooth ws i) p i
    change orbD 0 X p+orbD 1 Y p=_
    rw [xd,yd,d 0,d 1]
    unfold regularAreaResidual at H
    change lap S.μ v p+lap S.μ w p-1+2*(Real.cos p.2/Real.sin p.2)*orbD 1 v p+
      conformalDot S.μ v v p+twistEnergy S T p+S.Λ*Real.exp (2*w p)=0 at H
    have H' : lap S.μ v p+lap S.μ w p-1+2*(Real.cos p.2/Real.sin p.2)*orbD 1 v p+compactnessEnergy S T p=0 := by
      change lap S.μ v p+lap S.μ w p-1+2*(Real.cos p.2/Real.sin p.2)*orbD 1 v p+(conformalDot S.μ v v p+twistEnergy S T p+S.Λ*Real.exp (2*w p))=0
      linear_combination H
    unfold lap at H'
    linear_combination (norm:=(field_simp [sny];ring)) Real.sin p.2*H'
  have cl : closure Exterior=closedOrbitRect2 := by
    unfold Exterior closedOrbitRect2
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have H : EqOn (fun p=>orbD 0 X p+orbD 1 Y p)
      (fun p=>Real.sin p.2*(1-compactnessEnergy S T p+w p-v p)) closedOrbitRect2 :=
    E.of_subset_closure
      ((orbD_smooth Xs 0).continuous.add (orbD_smooth Ys 1).continuous).continuousOn
      (si.continuous.mul (((continuous_const.sub (compactnessEnergy_smooth S T).continuous).add ws.continuous).sub vs.continuous)).continuousOn
      (by rw [←cl];exact subset_closure) (by rw [cl])
  have yzero (x : ℝ) (hx : x∈Icc (0:ℝ) Real.pi) : Y (x,0)=0∧Y (x,Real.pi)=0 := by
    obtain ⟨a,b⟩ := compactness_axis_values S hx
    change Real.sin 0*orbD 1 g (x,0)+Real.cos 0*(v (x,0)-w (x,0))=0 ∧
      Real.sin Real.pi*orbD 1 g (x,Real.pi)+Real.cos Real.pi*(v (x,Real.pi)-w (x,Real.pi))=0
    change v (x,0)=w (x,0) at a
    change v (x,Real.pi)=w (x,Real.pi) at b
    simp [a,b]
  exact ⟨xd,H,yzero⟩

/-- Exact normalized version of the integrated q-equation (6.3). -/
theorem compactness_integral_identity :
    (∫ p in closedOrbitRect2, Real.sin p.2*compactnessEnergy S T p) =
      2*Real.pi+∫ p in closedOrbitRect2, Real.sin p.2*(S.a p-regularLogV S p) := by
  let v := regularLogV S
  let w := S.a
  let g := fun p=>v p+w p
  have vs := regularLogV_smooth S
  have ws := S.a_smooth
  have gs : ContDiff ℝ ∞ g := vs.add ws
  let X := fun p=>S.μ⁻¹^2*Real.sin p.2*orbD 0 g p
  let Y := fun p=>Real.sin p.2*orbD 1 g p+Real.cos p.2*(v p-w p)
  have si : ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.sin p.2) := sineCoord_smooth 1
  have co : ContDiff ℝ ∞ (fun p:OrbitPlane=>Real.cos p.2) := cosineCoord_smooth 1
  have Xs : ContDiff ℝ ∞ X := (contDiff_const.mul si).mul (orbD_smooth gs 0)
  have Ys : ContDiff ℝ ∞ Y := (si.mul (orbD_smooth gs 1)).add (co.mul (vs.sub ws))
  obtain ⟨_,H,yz⟩ := compactness_divFlux_on_rect S T
  have yzero (x:ℝ) (hx:x∈Icc 0 Real.pi) : Y (x,0)=0∧Y (x,Real.pi)=0 := yz x hx
  have xzero (p : OrbitPlane) (hp : Real.sin p.1=0) : X p=0 := by
    unfold X
    rw [show orbD 0 g p=orbD 0 v p+orbD 0 w p from orbD_add vs ws p 0,
      reflected_derivativeX_zero vs (regularLogV_reflected S) hp,
      reflected_derivativeX_zero ws S.a_reflected hp]
    ring
  have hxI : (∫ p in closedOrbitRect2,orbD 0 X p)=0 := by
    change (∫ p in orbitRect 0 Real.pi 0 Real.pi,dxConformal X p)=0
    rw [rect_integral_dxConformal_eq_boundary Real.pi_pos.le Real.pi_pos.le isOpen_univ
      (subset_univ _) (Xs.of_le (by simp)).contDiffOn]
    rw [show (fun y=>X (Real.pi,y)-X (0,y))=fun _=>0 from funext fun y=>by
      rw [xzero _ Real.sin_pi,xzero _ Real.sin_zero,sub_self],intervalIntegral.integral_zero]
  have hyI : (∫ p in closedOrbitRect2,orbD 1 Y p)=0 := by
    change (∫ p in orbitRect 0 Real.pi 0 Real.pi,dyConformal Y p)=0
    rw [rect_integral_dyConformal_eq_boundary Real.pi_pos.le Real.pi_pos.le isOpen_univ
      (subset_univ _) (Ys.of_le (by simp)).contDiffOn]
    trans ∫ x in (0:ℝ)..Real.pi,(0:ℝ)
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le Real.pi_pos.le] at hx
      change Y (x,Real.pi)-Y (x,0)=0
      rw [(yzero x hx).1,(yzero x hx).2,sub_self]
    · simp
  have xint := integralRect_continuous (orbD_smooth Xs 0).continuous
  have yint := integralRect_continuous (orbD_smooth Ys 1).continuous
  have hI : (∫ p in closedOrbitRect2,Real.sin p.2*(1-compactnessEnergy S T p+w p-v p))=0 := by
    have C : (∫ p in closedOrbitRect2,orbD 0 X p+orbD 1 Y p) =
        (∫ p in closedOrbitRect2,Real.sin p.2*(1-compactnessEnergy S T p+w p-v p)) :=
      setIntegral_congr_fun (isClosed_Icc.prod isClosed_Icc).measurableSet H
    rw [←C,integral_add xint yint,hxI,hyI,add_zero]
  have sini := integralRect_continuous si.continuous
  have ei := integralRect_continuous (si.continuous.mul (compactnessEnergy_smooth S T).continuous)
  have vi := integralRect_continuous (si.continuous.mul (ws.sub vs).continuous)
  have Q : (fun p=>Real.sin p.2*(1-compactnessEnergy S T p+w p-v p))=
      fun p=> (Real.sin p.2-Real.sin p.2*compactnessEnergy S T p)+Real.sin p.2*(w p-v p) := by
    funext p;ring
  change IntegrableOn (fun p=>Real.sin p.2*compactnessEnergy S T p) closedOrbitRect2 volume at ei
  change IntegrableOn (fun p=>Real.sin p.2*(w p-v p)) closedOrbitRect2 volume at vi
  rw [Q] at hI
  have IA := integral_add (sini.sub ei) vi
  change (∫ p in closedOrbitRect2,(Real.sin p.2-Real.sin p.2*compactnessEnergy S T p)+Real.sin p.2*(w p-v p))=
    (∫ p in closedOrbitRect2,Real.sin p.2-Real.sin p.2*compactnessEnergy S T p)+(∫ p in closedOrbitRect2,Real.sin p.2*(w p-v p)) at IA
  rw [IA,integral_sub sini ei,compactness_weight_mass] at hI
  linarith only [hI]

end TruthMines.Results.KerrDeSitterUniqueness
