/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentFixedSpinLevels
import Mathlib.Tactic

/-! The mass-level scalar equation is equivalent to the actual horizon
equation, with signed J preserved. It produces real ordered Kerr parameters,
not just roots of an auxiliary polynomial. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

def fixedSpinRadius (Λ m ρ : ℝ) : ℝ :=
  ρ*(1-(Λ/3)*ρ)/(2*m)
def fixedSpinAngular (J m : ℝ) : ℝ := J/m
def fixedSpinMass (Λ J m : ℝ) : ℝ :=
  m*(kdsXiScalar Λ (fixedSpinAngular J m))^2

theorem fixedSpinRadius_pos {Λ m ρ : ℝ} (hΛ : 0<Λ) (hm : 0<m)
    (hρ : ρ∈Ioo 0 (3/Λ)) : 0<fixedSpinRadius Λ m ρ := by
  have h : 0<1-(Λ/3)*ρ := by nlinarith [(lt_div_iff₀ hΛ).mp hρ.2]
  unfold fixedSpinRadius
  exact div_pos (mul_pos hρ.1 h) (by positivity)

theorem fixedSpinRadius_sq {Λ J m ρ : ℝ} (hm : 0<m) (hρ : 0<ρ)
    (h : fixedSpinAreaMassSq Λ J ρ=m^2) :
    (fixedSpinRadius Λ m ρ)^2=ρ-(1-(Λ/3)*ρ)*(fixedSpinAngular J m)^2 := by
  unfold fixedSpinAreaMassSq at h
  unfold fixedSpinRadius fixedSpinAngular
  field_simp [hρ.ne'] at h
  field_simp [hm.ne']
  nlinarith only [h]

theorem fixedSpinRadius_area {Λ J m ρ : ℝ} (hΛ : 0<Λ) (hm : 0<m)
    (hρ : 0<ρ) (h : fixedSpinAreaMassSq Λ J ρ=m^2) :
    ((fixedSpinRadius Λ m ρ)^2+(fixedSpinAngular J m)^2)/
      kdsXiScalar Λ (fixedSpinAngular J m)=ρ := by
  have hxi : 0<kdsXiScalar Λ (fixedSpinAngular J m) := by unfold kdsXiScalar; positivity
  rw [div_eq_iff hxi.ne',fixedSpinRadius_sq hm hρ h]
  unfold kdsXiScalar
  ring

theorem fixedSpinRadius_root {Λ J m ρ : ℝ} (hm : 0<m) (hρ : 0<ρ)
    (h : fixedSpinAreaMassSq Λ J ρ=m^2) :
    kdsDeltaRScalar Λ (fixedSpinMass Λ J m) (fixedSpinAngular J m)
      (fixedSpinRadius Λ m ρ)=0 := by
  let a:=fixedSpinAngular J m
  let r:=fixedSpinRadius Λ m ρ
  let ξ:=kdsXiScalar Λ a
  have hr := fixedSpinRadius_sq hm hρ h
  have hA : r^2+a^2=ξ*ρ := by
    change r^2=ρ-(1-(Λ/3)*ρ)*a^2 at hr
    unfold ξ kdsXiScalar
    rw [hr]
    ring
  have hB : 1-(Λ/3)*r^2=ξ*(1-(Λ/3)*ρ) := by
    rw [show r^2=ρ-(1-(Λ/3)*ρ)*a^2 from hr]
    unfold ξ kdsXiScalar
    ring
  have hC : 2*m*r=ρ*(1-(Λ/3)*ρ) := by
    unfold r fixedSpinRadius
    field_simp [hm.ne']
  change (r^2+a^2)*(1-(Λ/3)*r^2)-2*(m*ξ^2)*r=0
  rw [hA,hB]
  linear_combination -ξ^2*hC

theorem fixedSpinRadius_order {Λ J m u v : ℝ} (hΛ : 0<Λ) (hm : 0<m)
    (hu : u∈Ioo 0 (3/Λ)) (hv : v∈Ioo 0 (3/Λ))
    (hU : fixedSpinAreaMassSq Λ J u=m^2)
    (hV : fixedSpinAreaMassSq Λ J v=m^2) (huv : u<v) :
    fixedSpinRadius Λ m u<fixedSpinRadius Λ m v := by
  have hxi : 0<kdsXiScalar Λ (fixedSpinAngular J m) := by unfold kdsXiScalar; positivity
  have e := mul_pos (sub_pos.mpr huv) hxi
  have h := fixedSpinRadius_sq hm hu.1 hU
  have h' := fixedSpinRadius_sq hm hv.1 hV
  have hs : (fixedSpinRadius Λ m u)^2<(fixedSpinRadius Λ m v)^2 := by
    unfold kdsXiScalar at e
    linarith [h,h']
  exact (sq_lt_sq₀ (fixedSpinRadius_pos hΛ hm hu).le (fixedSpinRadius_pos hΛ hm hv).le).mp hs

def physicalHorizonArea (P : SubextremalKerrDeSitterParams) (r:ℝ) : ℝ :=
  (r^2+P.a^2)/kdsXiScalar P.Λ P.a

def physicalModelMass (P:SubextremalKerrDeSitterParams) : ℝ :=
  P.M/(kdsXiScalar P.Λ P.a)^2

theorem physicalModelMass_pos (P:SubextremalKerrDeSitterParams) :
    0<physicalModelMass P := by
  have h := P.Λ_pos
  unfold physicalModelMass kdsXiScalar
  positivity [P.M_pos]

theorem physicalRoot_area_mass (P:SubextremalKerrDeSitterParams) {r : ℝ}
    (hr : 0<r) (hroot : kdsDeltaRScalar P.Λ P.M P.a r=0) :
    let ρ:=physicalHorizonArea P r
    let m:=physicalModelMass P
    ρ∈Ioo 0 (3/P.Λ) ∧ fixedSpinAreaMassSq P.Λ P.komarAngularMomentum ρ=m^2 ∧
      r=fixedSpinRadius P.Λ m ρ ∧ P.a=fixedSpinAngular P.komarAngularMomentum m ∧
      P.M=fixedSpinMass P.Λ P.komarAngularMomentum m := by
  let ρ:=physicalHorizonArea P r
  let m:=physicalModelMass P
  let ξ:=kdsXiScalar P.Λ P.a
  have hΛ:=P.Λ_pos
  have hξ : 0<ξ := by unfold ξ kdsXiScalar; positivity
  have hm : 0<m := physicalModelMass_pos P
  have hρ : 0<ρ := div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg _)) hξ
  have hA : ξ*ρ=r^2+P.a^2 := by
    change ξ*((r^2+P.a^2)/ξ)=_
    field_simp [hξ.ne']
  have hB : 1-(P.Λ/3)*r^2=ξ*(1-(P.Λ/3)*ρ) := by
    rw [mul_sub,←mul_assoc,mul_comm ξ (P.Λ/3),mul_assoc,hA]
    unfold ξ kdsXiScalar
    ring
  have hC : 2*m*r=ρ*(1-(P.Λ/3)*ρ) := by
    unfold kdsDeltaRScalar at hroot
    rw [←hA,hB] at hroot
    apply mul_left_cancel₀ (pow_ne_zero 2 hξ.ne')
    change ξ^2*(2*(P.M/ξ^2)*r)=ξ^2*_
    field_simp [hξ.ne']
    nlinarith only [hroot]
  have ht : ρ<3/P.Λ := by
    apply (lt_div_iff₀ hΛ).2
    have e : 0<1-(P.Λ/3)*ρ :=
      pos_of_mul_pos_right (show 0<ρ*(1-(P.Λ/3)*ρ) by rw [←hC]; positivity) hρ.le
    nlinarith
  have hJ : P.komarAngularMomentum=m*P.a := by
    unfold SubextremalKerrDeSitterParams.komarAngularMomentum m physicalModelMass
    ring
  have ha : P.a=fixedSpinAngular P.komarAngularMomentum m := by
    unfold fixedSpinAngular
    rw [hJ]
    field_simp [hm.ne']
  have hM : P.M=fixedSpinMass P.Λ P.komarAngularMomentum m := by
    unfold fixedSpinMass
    rw [←ha]
    change _ = (P.M/ξ^2)*ξ^2
    field_simp [hξ.ne']
  have hr' : r=fixedSpinRadius P.Λ m ρ := by
    unfold fixedSpinRadius
    field_simp [hm.ne']
    linarith [hC]
  have hE : r^2=ρ-(1-(P.Λ/3)*ρ)*P.a^2 := by
    unfold ξ kdsXiScalar at hA
    linarith only [hA]
  have hs : (2*m*r)^2=(ρ*(1-(P.Λ/3)*ρ))^2 := congrArg (fun x:ℝ=>x^2) hC
  rw [mul_pow,mul_pow] at hs
  rw [hE] at hs
  have hH : fixedSpinAreaMassSq P.Λ P.komarAngularMomentum ρ=m^2 := by
    unfold fixedSpinAreaMassSq
    rw [hJ]
    field_simp [hρ.ne']
    linarith only [hs]
  exact ⟨⟨hρ,ht⟩,hH,hr',ha,hM⟩

theorem fixedSpinArea_triple_model {Λ J m im bh ch : ℝ}
    (hΛ : 0<Λ) (hm : 0<m) (him : im∈Ioo 0 (3/Λ)) (hbh : bh∈Ioo 0 (3/Λ))
    (hch : ch∈Ioo 0 (3/Λ)) (hib : im<bh) (hbc : bh<ch)
    (eim : fixedSpinAreaMassSq Λ J im=m^2)
    (ebh : fixedSpinAreaMassSq Λ J bh=m^2)
    (ech : fixedSpinAreaMassSq Λ J ch=m^2) :
    ∃ P : SubextremalKerrDeSitterParams, P.Λ=Λ ∧ P.M=fixedSpinMass Λ J m ∧
      P.a=fixedSpinAngular J m ∧ P.r_m=fixedSpinRadius Λ m im ∧
      P.r_b=fixedSpinRadius Λ m bh ∧ P.r_c=fixedSpinRadius Λ m ch ∧
      P.komarAngularMomentum=J ∧ physicalHorizonArea P P.r_b=bh ∧
      physicalHorizonArea P P.r_c=ch := by
  have hxi : 0<kdsXiScalar Λ (fixedSpinAngular J m) := by unfold kdsXiScalar; positivity
  let P : SubextremalKerrDeSitterParams :=
    ⟨Λ,fixedSpinMass Λ J m,fixedSpinAngular J m,
      fixedSpinRadius Λ m im,fixedSpinRadius Λ m bh,fixedSpinRadius Λ m ch,
      hΛ,by unfold fixedSpinMass; positivity,
      (fixedSpinRadius_pos hΛ hm him).le,
      fixedSpinRadius_order hΛ hm him hbh eim ebh hib,
      fixedSpinRadius_order hΛ hm hbh hch ebh ech hbc,
      fixedSpinRadius_root hm him.1 eim,fixedSpinRadius_root hm hbh.1 ebh,
      fixedSpinRadius_root hm hch.1 ech⟩
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · change (m*(kdsXiScalar Λ (fixedSpinAngular J m))^2)*(J/m)/
      (kdsXiScalar Λ (fixedSpinAngular J m))^2=J
    field_simp [hm.ne',hxi.ne']
  · exact fixedSpinRadius_area hΛ hm hbh.1 ebh
  · exact fixedSpinRadius_area hΛ hm hch.1 ech

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
