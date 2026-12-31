/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ToroidalBandTransport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The fixed-center toroidal defining function at the actual ring
horizon, and its explicit positive change of defining function.
This permits the compact-section divergence argument to use ordinary
spherical extension only in the meridional three-vector. -/

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace TruthMines.Results.BlackRingRigidity.Toroidal

def fixedMeridian (ν : ℝ) (x : E) : V3 :=
  WithLp.toLp 2 ![x 1,x 2,Real.sqrt (u2 x)-center ν]

def fixedLevel (ν : ℝ) (x : E) : ℝ :=
  ‖fixedMeridian ν x‖/radius ν

def fixedFactor (ν : ℝ) (x : E) : ℝ :=
  (fixedLevel ν x+1)*(u1 x+u2 x+1+2*center ν*Real.sqrt (u2 x))/
    ((u1 x+u2 x+1)^2*(rho ν x+1))

theorem fixedLevel_nonneg {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (x : E) :
    0≤fixedLevel ν x := div_nonneg (norm_nonneg _) (radius_pos hν hν1).le

theorem fixedFactor_pos {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (x : E) :
    0<fixedFactor ν x := by
  unfold fixedFactor
  have hR := sum_u_add_one_pos x
  have hC := center_pos hν hν1
  have hF := fixedLevel_nonneg hν hν1 x
  have hρ := rho_nonneg hν x
  positivity

theorem fixedLevel_square {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (x : E) :
    (radius ν)^2*(fixedLevel ν x)^2=u1 x+(Real.sqrt (u2 x)-center ν)^2 := by
  unfold fixedLevel
  rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero _ (radius_pos hν hν1).ne'),norm_sq3]
  simp [fixedMeridian,u1]

/-- Exact factorization of the two true defining functions, not merely
first-order contact on the horizon. -/
theorem rho_sub_one_eq_fixed {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (x : E) :
    rho ν x-1=(fixedLevel ν x-1)*fixedFactor ν x := by
  let R := u1 x+u2 x+1
  let C := center ν
  let w := Real.sqrt (u2 x)
  let s := fixedLevel ν x
  have hR : 0<R := sum_u_add_one_pos x
  have hw : w^2=u2 x := Real.sq_sqrt (u2_nonneg x)
  have hC : 0<C := center_pos hν hν1
  have hc := center_sq hν hν1
  have hr := radius_sq hν hν1
  have hs := fixedLevel_square hν hν1 x
  change (radius ν)^2*s^2=u1 x+(w-C)^2 at hs
  change C^2*(1-ν^2)=1 at hc
  change (radius ν)^2=C^2-1 at hr
  have hR' : R-2*C*w=(radius ν)^2*(s^2-1) := by
    dsimp [R]
    linear_combination -hw-hs+hr
  have hff := rho_factored hν x
  change (ν*rho ν x)^2*R^2=R^2-4*u2 x at hff
  have hD : (radius ν)^2=ν^2*C^2 := by
    unfold radius C
    ring
  have hN : (ν^2*C^2)*R^2*(rho ν x^2-1)=
      (R-2*C*w)*(R+2*C*w) := by
    linear_combination C^2*hff+R^2*hc+4*C^2*hw
  rw [hR',hD] at hN
  have hCancel : R^2*(rho ν x^2-1)=(s^2-1)*(R+2*C*w) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hν.ne') (pow_ne_zero 2 hC.ne'))
    linear_combination hN
  have hρp : 0<rho ν x+1 := by linarith [rho_nonneg hν x]
  change rho ν x-1=(s-1)*((s+1)*(R+2*C*w)/(R^2*(rho ν x+1)))
  field_simp [hR.ne',hρp.ne']
  linear_combination hCancel

theorem fixedLevel_eq_one_iff {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (x : E) :
    fixedLevel ν x=1 ↔ rho ν x=1 := by
  have he := rho_sub_one_eq_fixed hν hν1 x
  constructor
  · intro hx
    rw [hx,sub_self,zero_mul] at he
    exact sub_eq_zero.mp he
  · intro hx
    rw [hx,sub_self] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right
      (fixedFactor_pos hν hν1 x).ne')

def fixedDomain (ν : ℝ) : Set E := ringRegular ∩
  {x | 0<u2 x ∧ fixedMeridian ν x≠0}

theorem fixedMeridian_cont (ν : ℝ) : Continuous (fixedMeridian ν) := by
  have hw : Continuous (fun x : E=>Real.sqrt (u2 x)) := by unfold u2; fun_prop
  unfold fixedMeridian
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact hw.sub continuous_const

theorem fixedDomain_open (ν : ℝ) : IsOpen (fixedDomain ν) :=
  ringRegular_open.inter ((isOpen_lt continuous_const (by unfold u2; fun_prop : Continuous u2)).inter
    (isOpen_ne_fun (fixedMeridian_cont ν) continuous_const))

theorem fixedMeridian_cd (ν : ℝ) : ContDiffOn ℝ ∞ (fixedMeridian ν) (fixedDomain ν) := by
  have hw : ContDiffOn ℝ ∞ (fun x : E=>Real.sqrt (u2 x)) (fixedDomain ν) :=
    (by unfold u2; fun_prop : ContDiffOn ℝ ∞ u2 (fixedDomain ν)).sqrt (fun _ hx=>hx.2.1.ne')
  unfold fixedMeridian
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.contDiff.comp_contDiffOn
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun x : E=>x 1) (fixedDomain ν))
  · exact (by fun_prop : ContDiffOn ℝ ∞ (fun x : E=>x 2) (fixedDomain ν))
  · exact hw.sub contDiffOn_const

theorem fixedLevel_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ContDiffOn ℝ ∞ (fixedLevel ν) (fixedDomain ν) :=
  ((fixedMeridian_cd ν).norm ℝ (fun _ hx=>hx.2.2)).div_const _

theorem fixedFactor_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ContDiffOn ℝ ∞ (fixedFactor ν) (fixedDomain ν) := by
  have hu1 : ContDiffOn ℝ ∞ u1 (fixedDomain ν) := by unfold u1; fun_prop
  have hu2 : ContDiffOn ℝ ∞ u2 (fixedDomain ν) := by unfold u2; fun_prop
  have hw := hu2.sqrt (fun _ hx=>hx.2.1.ne')
  have hR : ContDiffOn ℝ ∞ (fun x : E=>u1 x+u2 x+1) (fixedDomain ν) :=
    (hu1.add hu2).add contDiffOn_const
  have hρ : ContDiffOn ℝ ∞ (rho ν) (fixedDomain ν) :=
    (contDiffOn_rho hν).mono inter_subset_left
  unfold fixedFactor
  exact (((fixedLevel_cd hν hν1).add contDiffOn_const).mul
    (hR.add (contDiffOn_const.mul hw))).div ((hR.pow 2).mul (hρ.add contDiffOn_const))
      fun x hx=>mul_ne_zero (pow_ne_zero _ (sum_u_add_one_pos x).ne')
        (by linarith [rho_nonneg hν x])

theorem horizon_fixedDomain {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : rho ν x=1) :
    x∈fixedDomain ν := by
  have hr : x∈ringRegular := (rho_pos_iff hν x).mp (by rw [hx]; norm_num)
  have hw := (rho_lt_inv_iff hν x).mp (by rw [hx]; exact (one_lt_inv₀ hν).mpr hν1)
  have hs := (fixedLevel_eq_one_iff hν hν1 x).mpr hx
  refine ⟨hr,hw,?_⟩
  intro hz
  rw [fixedLevel,hz,norm_zero,zero_div] at hs
  norm_num at hs

end TruthMines.Results.BlackRingRigidity.Toroidal
