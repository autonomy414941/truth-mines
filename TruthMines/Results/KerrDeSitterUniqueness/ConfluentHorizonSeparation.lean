/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentMassCoverage
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCoordinates
import all TruthMines.Results.KerrDeSitterUniqueness.ConfluentMassBranches
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The physical root separation is strictly decreasing throughout the
subextremal mass interval. The signs come from the actual horizon
quartic and the physical mass derivative at fixed signed J. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

theorem fixedSpinAngular_derivative (J : ℝ) {m : ℝ} (hm : m≠0) :
    HasDerivAt (fixedSpinAngular J) (-(fixedSpinAngular J m)/m) m := by
  convert (hasDerivAt_const m J).div (hasDerivAt_id m) hm using 1
  · ext x
    simp [fixedSpinAngular]
  · simp [fixedSpinAngular]
    ring

theorem fixedSpinMass_derivative (Λ J : ℝ) {m : ℝ} (hm : m≠0) :
    HasDerivAt (fixedSpinMass Λ J)
      (kdsXiScalar Λ (fixedSpinAngular J m)*(1-Λ*(fixedSpinAngular J m)^2)) m := by
  have hA := fixedSpinAngular_derivative J hm
  have hxi := ((hA.pow 2).const_mul (Λ/3)).const_add 1
  have H := (hasDerivAt_id m).mul (hxi.pow 2)
  convert H using 1
  · ext x
    simp [fixedSpinMass,kdsXiScalar]
  · simp [fixedSpinAngular,kdsXiScalar]
    field_simp [hm]
    ring

def radialRootRate (Λ M a r : ℝ) : ℝ :=
  2*r*(1-(Λ/3)*r^2)-(r^2+a^2)*(2*(Λ/3)*r)-2*M

theorem radialRootRate_derivative (Λ M a r : ℝ) :
    HasDerivAt (kdsDeltaRScalar Λ M a) (radialRootRate Λ M a r) r := by
  have dr := (hasDerivAt_id r).pow 2
  have H := ((dr.add_const (a^2)).mul ((dr.const_mul (Λ/3)).const_sub 1)).sub
    ((hasDerivAt_id r).const_mul (2*M))
  convert H using 1
  · ext x
    simp [kdsDeltaRScalar]
  · simp [radialRootRate]
    ring

theorem actual_radialRootRate_signs (P:SubextremalKerrDeSitterParams) :
    0<radialRootRate P.Λ P.M P.a P.r_b ∧ radialRootRate P.Λ P.M P.a P.r_c<0 := by
  have hF : kdsDeltaRScalar P.Λ P.M P.a = fun z=>
      (P.Λ/3)*(z-P.r_m)*(z-P.r_b)*(P.r_c-z)*(z+P.r_m+P.r_b+P.r_c) :=
    funext (Radial.delta_factor P)
  have d (r:ℝ) := (((((hasDerivAt_id r).sub_const P.r_m).const_mul (P.Λ/3)).mul
    ((hasDerivAt_id r).sub_const P.r_b)).mul ((hasDerivAt_id r).const_sub P.r_c)).mul
    ((((hasDerivAt_id r).add_const P.r_m).add_const P.r_b).add_const P.r_c)
  have hb := radialRootRate_derivative P.Λ P.M P.a P.r_b
  have hc := radialRootRate_derivative P.Λ P.M P.a P.r_c
  rw [hF] at hb hc
  have eb := hb.unique (d P.r_b)
  have ec := hc.unique (d P.r_c)
  simp [Pi.mul_apply] at eb ec
  have hl : 0<P.Λ/3 := by positivity [P.Λ_pos]
  have hm := P.r_m_nonneg
  have hp := Radial.rb_pos P
  have hq := Radial.rc_pos P
  constructor
  · rw [eb]
    have hh : 0<(P.Λ/3)*(P.r_b-P.r_m)*(P.r_c-P.r_b)*(P.r_b+P.r_m+P.r_b+P.r_c) :=
      mul_pos (mul_pos (mul_pos hl (sub_pos.mpr P.r_m_lt_r_b))
        (sub_pos.mpr P.r_b_lt_r_c)) (by linarith)
    convert hh using 1
  · rw [ec]
    have hh : 0<(P.Λ/3)*(P.r_c-P.r_m)*(P.r_c-P.r_b)*(P.r_c+P.r_m+P.r_b+P.r_c) :=
      mul_pos (mul_pos (mul_pos hl (sub_pos.mpr (P.r_m_lt_r_b.trans P.r_b_lt_r_c)))
        (sub_pos.mpr P.r_b_lt_r_c)) (by linarith)
    convert neg_lt_zero.mpr hh using 1

def fixedSpinParamRate (Λ J m r : ℝ) : ℝ :=
  -2*(fixedSpinAngular J m)^2/m*(1-(Λ/3)*r^2)-
    2*r*kdsXiScalar Λ (fixedSpinAngular J m)*(1-Λ*(fixedSpinAngular J m)^2)

theorem fixedSpinParamRate_neg {Λ J m r : ℝ} (hΛ : 0<Λ) (hm : 0<m) (hr : 0<r)
    (hA : Λ*(fixedSpinAngular J m)^2<1) (hR : 0<1-(Λ/3)*r^2) :
    fixedSpinParamRate Λ J m r<0 := by
  have hxi : 0<kdsXiScalar Λ (fixedSpinAngular J m) := by unfold kdsXiScalar; positivity
  have h1 : -2*(fixedSpinAngular J m)^2/m*(1-(Λ/3)*r^2)≤0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) hm.le) hR.le
  have h2 : 0<2*r*kdsXiScalar Λ (fixedSpinAngular J m)*(1-Λ*(fixedSpinAngular J m)^2) :=
    mul_pos (mul_pos (by positivity) hxi) (sub_pos.mpr hA)
  unfold fixedSpinParamRate
  linarith

theorem movingRadialRoot_rate {Λ J v dr : ℝ} {r : ℝ→ℝ} (hv : 0<v)
    (hder : HasDerivAt r dr v)
    (hroot : ∀ᶠ t in 𝓝 v,kdsDeltaRScalar Λ (fixedSpinMass Λ J (sqrt t))
      (fixedSpinAngular J (sqrt t)) (r t)=0) :
    radialRootRate Λ (fixedSpinMass Λ J (sqrt v)) (fixedSpinAngular J (sqrt v)) (r v)*dr+
      fixedSpinParamRate Λ J (sqrt v) (r v)/(2*sqrt v)=0 := by
  let m:=sqrt v
  have hm : 0<m := sqrt_pos.mpr hv
  have dS : HasDerivAt sqrt (1/(2*m)) v := hasDerivAt_sqrt hv.ne'
  have dA := (fixedSpinAngular_derivative J hm.ne').comp v dS
  have dM := (fixedSpinMass_derivative Λ J hm.ne').comp v dS
  have d := (((hder.pow 2).add (dA.pow 2)).mul
    (((hder.pow 2).const_mul (Λ/3)).const_sub 1)).sub ((dM.mul hder).const_mul 2)
  have d' : HasDerivAt (fun t=>kdsDeltaRScalar Λ (fixedSpinMass Λ J (sqrt t))
        (fixedSpinAngular J (sqrt t)) (r t)) 0 v :=
    (hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq hroot
  have d0 : HasDerivAt (((r^2 + (fixedSpinAngular J ∘ sqrt)^2) *
      (fun x=>1-Λ/3*(r^2) x)) - (fun y=>2*((fixedSpinMass Λ J ∘ sqrt)*r) y)) 0 v := by
    convert d' using 1
    ext x
    simp [kdsDeltaRScalar,Pi.pow_apply,mul_assoc]
  have h := d.unique d0
  simp only [Nat.cast_ofNat,Pi.pow_apply,Pi.add_apply,Function.comp_apply] at h
  norm_num at h
  unfold radialRootRate fixedSpinParamRate
  change _ = 0
  convert h using 1
  ring

namespace FixedSpinAreaLevels.MassBranches
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} (B : K.MassBranches)
local notation "H" => fixedSpinAreaMassSq Λ J

theorem subextremal_spin_bound (B : K.MassBranches) {v : ℝ} (hv : v∈K.interiorMassInterval) :
    Λ*(fixedSpinAngular J (sqrt v))^2<1 := by
  have hp:=K.mass_pos (Ioo_subset_Icc_self hv)
  have hi:=B.inner_mem_open hv
  have hr := fixedSpinRadius_pos K.lambdaPos (sqrt_pos.mpr hp)
    (B.areas_physical (Ioo_subset_Icc_self hv)).1
  have hs := fixedSpinRadius_sq (J:=J) (sqrt_pos.mpr hp) hi.1
    (show H (B.inner v)=(sqrt v)^2 by rw [sq_sqrt hp.le,B.inner_eq _ (Ioo_subset_Icc_self hv)])
  have h : Λ*B.inner v<3/4 := by
    have e := mul_lt_mul_of_pos_left hi.2 K.lambdaPos
    have hc := K.c_mem.2
    have hcrit : ColdArea.criticalArea<3/4 := by
      unfold ColdArea.criticalArea
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num),Real.sqrt_nonneg 3]
    exact (e.trans hc).trans hcrit
  have hΛ := K.lambdaPos
  have hrad : 0<(fixedSpinRadius Λ (sqrt v) (B.inner v))^2 := sq_pos_of_pos hr
  have he : (1-(Λ/3)*B.inner v)*(Λ*(fixedSpinAngular J (sqrt v))^2)<Λ*B.inner v := by
    have e := mul_pos hΛ hrad
    rw [hs] at e
    nlinarith only [e]
  by_contra! hn
  have hpos : 0≤1-(Λ/3)*B.inner v := by nlinarith
  have e := mul_le_mul_of_nonneg_left hn hpos
  nlinarith only [e,he,h]

theorem radius_lapse_factor_pos {v ρ : ℝ} (hv : v∈K.massInterval)
    (hρ : ρ∈Ioo 0 (3/Λ)) (he : H ρ=v) :
    0<1-(Λ/3)*(fixedSpinRadius Λ (sqrt v) ρ)^2 := by
  have hp:=K.mass_pos hv
  have hΛ:=K.lambdaPos
  have hs:=fixedSpinRadius_sq (J:=J) (sqrt_pos.mpr hp) hρ.1 (he.trans (sq_sqrt hp.le).symm)
  have h : 0<1-(Λ/3)*ρ := by nlinarith [(lt_div_iff₀ hΛ).mp hρ.2]
  rw [hs]
  nlinarith only [h,mul_nonneg (div_nonneg hΛ.le (by norm_num:0≤(3:ℝ)))
    (mul_nonneg h.le (sq_nonneg (fixedSpinAngular J (sqrt v))))]

theorem black_cosm_radius_derivative_signs {v : ℝ} (hv : v∈K.interiorMassInterval) :
    0<deriv B.blackRadius v ∧ deriv B.cosmRadius v<0 := by
  have hvc : v∈K.massInterval := Ioo_subset_Icc_self hv
  have hp:=K.mass_pos hvc
  have hp' := sqrt_pos.mpr hp
  have hs:=B.subextremal_spin_bound hv
  have ha:=B.areas_physical hvc
  have hb:=fixedSpinRadius_pos K.lambdaPos hp' ha.2.1
  have hc:=fixedSpinRadius_pos K.lambdaPos hp' ha.2.2
  have hRb:=radius_lapse_factor_pos (K:=K) hvc ha.2.1 (B.black_eq _ hvc)
  have hRc:=radius_lapse_factor_pos (K:=K) hvc ha.2.2 (B.cosm_eq _ hvc)
  obtain ⟨P,hl,hM,haP,hiP,hbP,hcP,_,_,_⟩ := B.actual_model_at hv
  have sign := actual_radialRootRate_signs P
  rw [hl,hM,haP,hbP,hcP] at sign
  have hev : ∀ᶠ t in 𝓝 v, t∈K.interiorMassInterval :=
    isOpen_Ioo.mem_nhds hv
  have db := movingRadialRoot_rate hp ((B.radii_smooth_at hv).2.1.differentiableAt (by simp)).hasDerivAt
    (hev.mono fun t ht=>fixedSpinRadius_root (J:=J)
      (sqrt_pos.mpr (K.mass_pos (Ioo_subset_Icc_self ht)))
      (B.areas_physical (Ioo_subset_Icc_self ht)).2.1.1
      ((B.black_eq _ (Ioo_subset_Icc_self ht)).trans (sq_sqrt (K.mass_pos (Ioo_subset_Icc_self ht)).le).symm))
  have dc := movingRadialRoot_rate hp ((B.radii_smooth_at hv).2.2.differentiableAt (by simp)).hasDerivAt
    (hev.mono fun t ht=>fixedSpinRadius_root (J:=J)
      (sqrt_pos.mpr (K.mass_pos (Ioo_subset_Icc_self ht)))
      (B.areas_physical (Ioo_subset_Icc_self ht)).2.2.1
      ((B.cosm_eq _ (Ioo_subset_Icc_self ht)).trans (sq_sqrt (K.mass_pos (Ioo_subset_Icc_self ht)).le).symm))
  have hpb : fixedSpinParamRate Λ J (sqrt v) (B.blackRadius v)/(2*sqrt v)<0 :=
    div_neg_of_neg_of_pos (fixedSpinParamRate_neg K.lambdaPos hp' hb hs hRb) (by positivity)
  have hpc : fixedSpinParamRate Λ J (sqrt v) (B.cosmRadius v)/(2*sqrt v)<0 :=
    div_neg_of_neg_of_pos (fixedSpinParamRate_neg K.lambdaPos hp' hc hs hRc) (by positivity)
  constructor
  · by_contra! hn
    have e:=mul_nonpos_of_nonneg_of_nonpos sign.1.le hn
    linarith only [e,db,hpb]
  · by_contra! hn
    have e:=mul_nonpos_of_nonpos_of_nonneg sign.2.le hn
    linarith only [e,dc,hpc]

def separation (v:ℝ) : ℝ := (B.cosmRadius v-B.blackRadius v)/2

def coldSeparation : ℝ := B.separation (H K.c)

theorem separation_continuous : ContinuousOn B.separation K.massInterval :=
  (B.radii_continuous.2.2.sub B.radii_continuous.2.1).div_const _

theorem separation_smooth_at {v : ℝ} (hv : v∈K.interiorMassInterval) :
    ContDiffAt ℝ ∞ B.separation v :=
  ((B.radii_smooth_at hv).2.2.sub (B.radii_smooth_at hv).2.1).div_const _

theorem separation_derivative_neg {v : ℝ} (hv : v∈K.interiorMassInterval) :
    deriv B.separation v<0 := by
  have hs := B.radii_smooth_at hv
  have d := (((hs.2.2.differentiableAt (by simp)).hasDerivAt).sub
    ((hs.2.1.differentiableAt (by simp)).hasDerivAt)).div_const 2
  rw [show deriv B.separation v=_ from d.deriv]
  have h:=B.black_cosm_radius_derivative_signs hv
  linarith [h.1,h.2]

theorem separation_strictAnti : StrictAntiOn B.separation K.massInterval := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) B.separation_continuous
  intro x hx
  change x∈interior (Icc (H K.c) (H K.n)) at hx
  rw [interior_Icc] at hx
  exact B.separation_derivative_neg hx

theorem separation_n_zero : B.separation (H K.n)=0 := by
  simp [separation,blackRadius,cosmRadius,B.endpoint_n_black,B.endpoint_n_cosm]

theorem coldSeparation_pos : 0<B.coldSeparation := by
  unfold coldSeparation
  rw [←B.separation_n_zero]
  exact B.separation_strictAnti
    ⟨le_rfl,K.mass_levels.2.le⟩ ⟨K.mass_levels.2.le,le_rfl⟩ K.mass_levels.2

end FixedSpinAreaLevels.MassBranches
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
