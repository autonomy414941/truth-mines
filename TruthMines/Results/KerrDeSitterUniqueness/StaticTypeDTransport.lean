/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.ZeroAngularMomentum
public import TruthMines.Results.KerrDeSitterUniqueness.TypeDFirstIntegrals
public import TruthMines.Results.KerrDeSitterUniqueness.ChiralQuotientCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # The real zero-spin type-D first integrals.
The twist and boost vanish by the actual zero-angular-momentum
reduction. The nonzero real Weyl coefficient and both gradients of
the positive reciprocal conformal factor follow from the homogeneous
chiral transport, with no choice of a complex cube-root branch. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
open TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

def R (p:OrbitPlane):ℝ := Real.exp (-S.a p)
def Rc (p:OrbitPlane):ℂ := (R S p:ℂ)
def mid : OrbitPlane := (Real.pi/2,Real.pi/2)
theorem mid_in : mid∈Exterior :=
  ⟨⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩,⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩
theorem R_smooth : ContDiff ℝ ∞ (R S) := Real.contDiff_exp.comp S.a_smooth.neg
theorem R_pos (p:OrbitPlane) : 0<R S p := Real.exp_pos _
theorem Rc_diff (p:OrbitPlane) : ComplexDiffAt (Rc S) p :=
  ComplexDiffAt.ofReal ((R_smooth S).differentiable (by simp) p)
theorem R_rate (i:OrbitSlot) (p:OrbitPlane) :
    orbD i (R S) p= -R S p*orbD i S.a p := by
  unfold R
  rw [orbD_exp S.a_smooth.neg,orbD_neg S.a_smooth]
  ring

variable (hJ:P.J=0) (hlam:P.lam=(fun _=>0))
include hJ in
theorem twist_zero (p:OrbitPlane)(hp:p∈Exterior):jz S P p=0 := by
  have z:=zero_spin_derivatives S P hJ p hp
  unfold jz wirtingerTwist
  rw [dzConformal_ofReal,z.1,z.2.1]
  simp

include hJ hlam in
theorem beta_zero (p:OrbitPlane)(hp:p∈Exterior):β S P p=0 := by
  have jt : wirtingerTwist S.μ S.V P.Y p=0 := twist_zero S P hJ p hp
  unfold β coulombBoostDrift
  rw [jt,hlam]
  simp [dzConformal_const]

include hJ hlam in
theorem G_real_imag (p:OrbitPlane)(hp:p∈Exterior):
    TypeD.G S P p=((S.μ⁻¹*(dxConformal S.V p/S.V p):ℝ):ℂ)-
      Complex.I*((dyConformal S.U p/S.U p:ℝ):ℂ) := by
  have jt : wirtingerTwist S.μ S.V P.Y p=0 := twist_zero S P hJ p hp
  unfold TypeD.G TypeD.C L coulombShearC wirtingerAreaGrad wirtingerRatioGrad
  rw [hlam]
  simp only [Real.exp_zero,Complex.ofReal_one,one_mul,jt,map_zero,mul_zero,add_zero]
  simp only [dzConformal_ofReal,←Complex.ofReal_inv,map_sub,map_div₀,
    Complex.conj_ofReal,map_mul,Complex.conj_I,map_ofNat]
  apply Complex.ext <;>
    simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
      Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im] <;> ring

include hJ hlam in
theorem gradient_ratios (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    dxConformal S.V p/S.V p=dxConformal S.a p ∧
      dyConformal S.U p/S.U p=dyConformal S.a p:=by
  have e:=T.Az p hp
  rw [beta_zero S P hJ hlam p hp,add_zero,G_real_imag S P hJ hlam p hp,dzConformal_ofReal] at e
  have r:=congrArg Complex.re e
  have k:=congrArg Complex.im e
  simp only [←Complex.ofReal_inv,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im] at r k
  norm_num at r k
  constructor
  · apply mul_left_cancel₀ (inv_ne_zero S.μ_pos.ne')
    linear_combination -r
  · linear_combination -k

include hJ hlam in
theorem R_transport (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    dzConformal S.μ (Rc S) p= -TypeD.G S P p/2*Rc S p ∧
      dbarConformal S.μ (Rc S) p= -F S P p/2*Rc S p := by
  have z:=T.Az p hp
  have b:=T.Ab p hp
  rw [beta_zero S P hJ hlam p hp,add_zero] at z
  rw [beta_zero S P hJ hlam p hp,map_zero,sub_zero] at b
  have e:(fun q:OrbitPlane=>((-S.a q:ℝ):ℂ))=fun q=>-(S.a q:ℂ) := by funext q;push_cast;rfl
  unfold Rc R
  rw [dzConformal_exp_ofReal S.μ (S.a_smooth.differentiable (by simp) p).fun_neg,
      dbarConformal_exp_ofReal S.μ (S.a_smooth.differentiable (by simp) p).fun_neg,
      e,dzConformal_neg,dbarConformal_neg]
  constructor
  · linear_combination -(Real.exp (-S.a p):ℂ)/2*z
  · linear_combination -(Real.exp (-S.a p):ℂ)/2*b

include hJ hlam in
theorem BT_value (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    BT S P p=Rc S p*((S.μ⁻¹*dxConformal S.a p/S.U p:ℝ):ℂ):=by
  have z:=T.Az p hp
  have b:=T.Ab p hp
  rw [beta_zero S P hJ hlam p hp,add_zero] at z
  rw [beta_zero S P hJ hlam p hp,map_zero,sub_zero] at b
  unfold BT xp xm timePref Rc R
  rw [hlam]
  simp only [zero_div,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [←z,←b,dzConformal_ofReal,dbarConformal_ofReal]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (U_pos S hp).ne']
  ring

include hJ hlam in
theorem BV_value (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    BV S P p=Complex.I*Rc S p*((dyConformal S.a p/S.V p:ℝ):ℂ):=by
  have z:=T.Az p hp
  have b:=T.Ab p hp
  rw [beta_zero S P hJ hlam p hp,add_zero] at z
  rw [beta_zero S P hJ hlam p hp,map_zero,sub_zero] at b
  unfold BV xp xm axialPref Rc R
  rw [hlam]
  simp only [zero_div,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [←z,←b,dzConformal_ofReal,dbarConformal_ofReal]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (V_pos S hp).ne']
  ring

include hJ hlam in
theorem gradient_constants (T:Transport S P):
    ∃c d:ℝ,∀p∈Exterior,
      S.μ⁻¹*orbD 0 (R S) p= -c*R S p*S.U p ∧
      orbD 1 (R S) p= -d*R S p*S.V p := by
  have hc:Convex ℝ Exterior:=(convex_Ioo _ _).prod (convex_Ioo _ _)
  have ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have r0(p:OrbitPlane)(_hp:p∈Exterior):Rc S p≠0:=Complex.ofReal_ne_zero.mpr (R_pos S p).ne'
  have BTc:=chiral_ratio_const hc ho S.μ_pos.ne'
    (fun p hp=>(transport_factors S P T p hp).2.2.1)
    (fun p _=>Rc_diff S p) r0
    (fun p hp=>(transport_factors S P T p hp).1.1)
    (fun p hp=>(R_transport S P hJ hlam T p hp).1)
    (fun p hp=>(transport_factors S P T p hp).1.2)
    (fun p hp=>(R_transport S P hJ hlam T p hp).2)
  have dvz(p:OrbitPlane)(hp:p∈Exterior):dzConformal S.μ (BV S P) p= -TypeD.G S P p/2*BV S P p:=by
    have e:=(transport_factors S P T p hp).2.1.1
    have d:=zero_spin_derivatives S P hJ p hp
    rw [dzConformal_ofReal,d.2.2.1,d.2.2.2] at e
    simpa using e
  have dvb(p:OrbitPlane)(hp:p∈Exterior):dbarConformal S.μ (BV S P) p= -F S P p/2*BV S P p:=by
    have e:=(transport_factors S P T p hp).2.1.2
    have d:=zero_spin_derivatives S P hJ p hp
    rw [dbarConformal_ofReal,d.2.2.1,d.2.2.2] at e
    simpa using e
  have BVc:=chiral_ratio_const hc ho S.μ_pos.ne'
    (fun p hp=>(transport_factors S P T p hp).2.2.2.1)
    (fun p _=>Rc_diff S p) r0 dvz
    (fun p hp=>(R_transport S P hJ hlam T p hp).1) dvb
    (fun p hp=>(R_transport S P hJ hlam T p hp).2)
  let c:=((BT S P mid)/(Rc S mid)).re
  let d:=((BV S P mid)/(Rc S mid)).im
  refine ⟨c,d,?_⟩
  intro p hp
  have et:=congrArg Complex.re (BTc p hp mid mid_in)
  have ev:=congrArg Complex.im (BVc p hp mid mid_in)
  rw [BT_value S P hJ hlam T p hp] at et
  rw [BV_value S P hJ hlam T p hp] at ev
  have t:(Rc S p*((S.μ⁻¹*dxConformal S.a p/S.U p:ℝ):ℂ))/Rc S p=
      ((S.μ⁻¹*dxConformal S.a p/S.U p:ℝ):ℂ):=by field_simp [r0 p hp]
  have v:(Complex.I*Rc S p*((dyConformal S.a p/S.V p:ℝ):ℂ))/Rc S p=
      Complex.I*((dyConformal S.a p/S.V p:ℝ):ℂ):=by field_simp [r0 p hp]
  rw [t,Complex.ofReal_re] at et
  rw [v,Complex.mul_im] at ev
  simp only [Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add] at ev
  have ec:= (div_eq_iff (U_pos S hp).ne').mp (show S.μ⁻¹*orbD 0 S.a p/S.U p=c from et)
  have ed:= (div_eq_iff (V_pos S hp).ne').mp (show orbD 1 S.a p/S.V p=d from ev)
  rw [R_rate,R_rate]
  constructor
  · linear_combination -R S p*ec
  · linear_combination -R S p*ed

end TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
