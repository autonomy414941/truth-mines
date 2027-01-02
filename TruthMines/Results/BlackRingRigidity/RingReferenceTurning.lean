/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingTurningProjection
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact divided stationary-tangent Hessian of the real balanced
ring.  Both coefficients are regular at the horizon. -/

@[expose] public noncomputable section
open Set Matrix Filter Topology TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.RingComparison (levelDomain levelDomain_open)

def turningCoefficient (ν : ℝ) (x : E) :=
  (1/(ν*(ringEta x)^2))*((ringEta x)^2-1)*ergoregionCubic ν (ringEta x)/
    (rho ν x*2*(1+ν^2)^2)*(1/(cross ν*(1+ringEta x)))^2

def shapeCoefficient (ν : ℝ) (x : E) :=
  (1/(ν*(ringEta x)^2))*(ringXi x-ringEta x)*((ringEta x)^2-1)/
    (rho ν x*scaleSq ν*F ν (ringXi x))

theorem cross_ne_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) : cross ν≠0 := by
  intro h
  have hz := cross_sq hν
  rw [h,zero_pow two_ne_zero] at hz
  have hp : 0<2*ν^2*(1+ν)^3/((1-ν)^2*(1+ν^2)^2) :=
    div_pos (by positivity) (mul_pos (sq_pos_of_pos (sub_pos.mpr hν1)) (by positivity))
  exact hp.ne' hz.symm

theorem levelDomain_eta_lt {ν : ℝ} {x : E} (hx : x∈levelDomain ν) :
    ringEta x< -1 := by
  have hu : 0<u2 x := lt_of_le_of_ne (u2_nonneg x)
    (fun h=>hx.2 ((mem_ringAxis_iff x).mpr h.symm))
  have hσ : 0<sigma0 x := hx.1
  have hsq := ringEta_square_excess hσ
  have hd : 0<(2/sigma0 x)^2 := sq_pos_of_pos (div_pos (by norm_num) hσ)
  have hp : 0<(ringEta x)^2-1 := by
    rw [hsq]
    positivity
  nlinarith [ringEta_le_neg_one hx.1]

theorem chartJac_timeVector {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈slit ν) :
    chartJac ν x *ᵥ e 0=e 0 := by
  ext i
  obtain ⟨h0,h1,h2,h3,h4⟩ := chartJac_entry hν hx 0
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_five,e,Pi.single_apply,h0,h1,h2,h3,h4,
      scaledDXi,scaledDEta,ringDu1,ringDu2,ringOm1,ringOm2]

theorem eta_tangent_of_levelPair {ν : ℝ} (hν : 0<ν) {x u : E} (hx : x∈ringRegular)
    (hu : levelPair ν x u=0) : ∑ i,D i ringEta x*u i=0 := by
  have hη : ringEta x≠0 := by linarith [ringEta_le_neg_one hx]
  unfold levelPair rhoCov at hu
  simp only [D_rho_eta hν hx,div_eq_mul_inv,Finset.mul_sum] at hu
  have h : (ν*(ringEta x)^2)⁻¹ * ∑ i,D i ringEta x*u i=0 := by
    rw [Finset.mul_sum]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hu
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (mul_ne_zero hν.ne' (pow_ne_zero _ hη)))

theorem chartJac_tangent {ν : ℝ} (hν : 0<ν) {x u : E} (hx : x∈slit ν)
    (hu : levelPair ν x u=0) :
    (chartJac ν x *ᵥ u) 2=0 ∧ (chartJac ν x *ᵥ u) 0=u 0 := by
  have hη := eta_tangent_of_levelPair hν hx.1 hu
  constructor
  · simp only [Matrix.mulVec,dotProduct,chartJac_eta]
    exact hη
  · have h0 (i : I) := (chartJac_entry hν hx i).1
    have h2 (i : I) := (chartJac_entry hν hx i).2.2.1
    simp only [Matrix.mulVec,dotProduct,h0,add_mul,Finset.sum_add_distrib]
    have he : ∑ i,efBt ν (ringEta x)*(2/sigma0 x)*scaledDEta x i*u i=0 := by
      have hterm (i : I) : efBt ν (ringEta x)*(2/sigma0 x)*scaledDEta x i*u i =
          efBt ν (ringEta x)*(D i ringEta x*u i) := by
        rw [← chartJac_eta,h2 i]
        ring
      simp_rw [hterm,← Finset.mul_sum,hη,mul_zero]
    rw [he,add_zero]
    simp [Fin.sum_univ_five,e,Pi.single_apply]

theorem turning_slit {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x u : E} (hx : x∈slit ν)
    (hu : levelPair ν x u=0) (ht : form (reference ν x) (e 0) u=0) :
    form (scalarHessian (reference ν) (rho ν) x) u u =
      (rho ν x-1)*(turningCoefficient ν x*(u 0)^2+
        shapeCoefficient ν x*form (reference ν x) u u) := by
  have hy := chart_mapsTo hν hν1 hx
  have hU := chartJac_tangent hν hx hu
  have htime : form (metric ν (chart ν x)) (e 0) (chartJac ν x *ᵥ u)=0 := by
    rw [← chartJac_timeVector hν hx,← form_pullback,chart_pullback hν hν1 hx]
    exact ht
  rw [rhoHessian_tangent hν hx.1 (eta_tangent_of_levelPair hν hx.1 hu),
    etaHessian_pullback hν hν1 hx,
    etaHessian_stationary_tangent hν hν1 hy (strict_eta hx) hU.1 htime,
    hU.2,← form_pullback,chart_pullback hν hν1 hx]
  rw [show chart ν x 1=ringXi x from rfl,show chart ν x 2=ringEta x from rfl]
  have hρ : 0<rho ν x := (rho_pos_iff hν x).mpr hx.1
  have hh : 1+ν*ringEta x=(rho ν x-1)/rho ν x := by
    apply (eq_div_iff hρ.ne').mpr
    linear_combination rho_eta_product hν hx.1
  have hGη : G ν (ringEta x)≠0 := hy.2.2.2.1
  have hFξ : F ν (ringXi x)≠0 := hy.1
  have hd : ringXi x-ringEta x≠0 := hy.2.2.2.2
  have hR : scaleSq ν≠0 := (nonzero_scales hν hν1).1
  have hC := cross_ne_zero hν hν1
  have hEta : ringEta x≠0 := by linarith [strict_eta hx]
  have hη1 : 1+ringEta x≠0 := by linarith [strict_eta hx]
  unfold turningCoefficient shapeCoefficient radialRadial G
  rw [hh]
  field_simp [hρ.ne',hGη,hFξ,hd,hR,hC,hη1,hEta,hν.ne',show 1+ν^2≠0 by positivity]
  ring

theorem turningCoefficient_horizon {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : rho ν x=1) : turningCoefficient ν x= -(1-ν)^3/(4*ν^2) := by
  unfold turningCoefficient
  rw [hx,eta_horizon hν hx]
  have h := horizon_divided_scalar hν hν1 1
  simpa using h

theorem turningCoefficient_negative {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈levelDomain ν) (hr : 1≤rho ν x) (ht : 0≤reference ν x 0 0) :
    turningCoefficient ν x<0 := by
  have hρ : 0<rho ν x := zero_lt_one.trans_le hr
  have hη := levelDomain_eta_lt hx
  have hη0 : ringEta x≠0 := by linarith
  have hp : 0<(ringEta x)^2-1 := by nlinarith [mul_pos (by linarith : 0< -1-ringEta x) (by linarith : 0<1-ringEta x)]
  have hξ := ring_fx_bounds hν hx.1
  have hfx : 0<1+2*ν*ringXi x+ν^2 := (sq_pos_of_pos (sub_pos.mpr hν1)).trans_le hξ.1
  rw [reference_time_component] at ht
  have hfy : 1+2*ν*ringEta x+ν^2≤0 := by
    have h := mul_nonneg ht hfx.le
    rw [div_mul_cancel₀ _ hfx.ne'] at h
    linarith
  have hη₁ : -1/ν≤ringEta x := by
    have hprod := rho_eta_product hν hx.1
    have ht : ν*ringEta x= -1/rho ν x := (eq_div_iff hρ.ne').mpr hprod
    have hl : -1≤ -1/rho ν x := (le_div_iff₀ hρ).mpr (by linarith)
    apply (div_le_iff₀ hν).mpr
    linarith
  have hη₂ : ringEta x≤ -(1+ν^2)/(2*ν) :=
    (le_div_iff₀ (by positivity : 0<2*ν)).mpr (by linarith)
  have hP := ergoregionCubic_neg hν hν1 hη₁ hη₂
  have hC := cross_ne_zero hν hν1
  have hη1 : 1+ringEta x≠0 := by linarith
  unfold turningCoefficient
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (one_div_pos.mpr (mul_pos hν (sq_pos_of_ne_zero hη0))) hp) hP) (by positivity))
    (sq_pos_of_ne_zero (one_div_ne_zero (mul_ne_zero hC hη1)))


private theorem rho_pos_levelDomain {ν : ℝ} (hν : 0<ν) {x : E}
    (hx : x∈levelDomain ν) : 0<rho ν x := (rho_pos_iff hν x).mpr hx.1

theorem turningCoefficient_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ContDiffOn ℝ ∞ (turningCoefficient ν) (levelDomain ν) := by
  have hη := contDiffOn_ringEta.mono (show levelDomain ν⊆ringRegular from diff_subset)
  have hρ := (contDiffOn_rho hν).mono (show levelDomain ν⊆ringRegular from diff_subset)
  have hP : ContDiffOn ℝ ∞ (fun x=>ergoregionCubic ν (ringEta x)) (levelDomain ν) := by
    unfold ergoregionCubic
    fun_prop
  have hη0 : ∀ x∈levelDomain ν, ringEta x≠0 :=
    fun x hx=>by linarith [levelDomain_eta_lt hx]
  have hη1 : ∀ x∈levelDomain ν, 1+ringEta x≠0 :=
    fun x hx=>by linarith [levelDomain_eta_lt hx]
  unfold turningCoefficient
  exact ((((contDiffOn_const.div (contDiffOn_const.mul (hη.pow 2))
    (fun x hx=>mul_ne_zero hν.ne' (pow_ne_zero _ (hη0 x hx)))).mul
      ((hη.pow 2).sub contDiffOn_const)).mul hP).div
      ((hρ.mul contDiffOn_const).mul contDiffOn_const)
      (fun x hx=>mul_ne_zero (mul_ne_zero (rho_pos_levelDomain hν hx).ne' (by norm_num))
        (pow_ne_zero _ (by positivity)))).mul
        ((contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_const.add hη))
          (fun x hx=>mul_ne_zero (cross_ne_zero hν hν1) (hη1 x hx))).pow 2)

theorem shapeCoefficient_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ContDiffOn ℝ ∞ (shapeCoefficient ν) (levelDomain ν) := by
  have hη := contDiffOn_ringEta.mono (show levelDomain ν⊆ringRegular from diff_subset)
  have hξ := contDiffOn_ringXi.mono (show levelDomain ν⊆ringRegular from diff_subset)
  have hρ := (contDiffOn_rho hν).mono (show levelDomain ν⊆ringRegular from diff_subset)
  have hF : ContDiffOn ℝ ∞ (fun x=>F ν (ringXi x)) (levelDomain ν) := by
    unfold F
    exact contDiffOn_const.add (contDiffOn_const.mul hξ)
  have hη0 : ∀ x∈levelDomain ν, ringEta x≠0 :=
    fun x hx=>by linarith [levelDomain_eta_lt hx]
  unfold shapeCoefficient
  exact (((contDiffOn_const.div (contDiffOn_const.mul (hη.pow 2))
    (fun x hx=>mul_ne_zero hν.ne' (pow_ne_zero _ (hη0 x hx)))).mul
      (hξ.sub hη)).mul ((hη.pow 2).sub contDiffOn_const)).div
      ((hρ.mul contDiffOn_const).mul hF)
      (fun x hx=>mul_ne_zero (mul_ne_zero (rho_pos_levelDomain hν hx).ne'
        (nonzero_scales hν hν1).1) (F_ref_pos hν hν1 hx.1).ne')

theorem scalarHessian_cd {ν : ℝ} {g : MetricField} {U : Set E}
    (hν : 0<ν) (h : StationaryVacuum ν g U) (i j : I) :
    ContDiffOn ℝ ∞ (fun x=>scalarHessian g (rho ν) x i j) (U∩ringRegular) := by
  have hD (k : I) : ContDiffOn ℝ ∞ (D k (rho ν)) (U∩ringRegular) :=
    (rhoCov_smooth hν k).mono inter_subset_right
  have hsec : ContDiffOn ℝ ∞ (D i (D j (rho ν))) (U∩ringRegular) :=
    ((hD j).fderiv_of_isOpen (h.domain.inter ringRegular_open) (by simp)).clm_apply contDiffOn_const
  unfold scalarHessian
  exact hsec.sub (ContDiffOn.sum fun k _=>
    (Coordinate.smooth_christoffel e h.domain h.smooth
      (fun x hx=>(h.determinant x hx).ne) k i j).mono inter_subset_left |>.mul (hD k))

theorem form_cd {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : Set α} {m : α→Matrix I I ℝ} {u v : α→E}
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun x=>m x i j) A)
    (hu : ContDiffOn ℝ ∞ u A) (hv : ContDiffOn ℝ ∞ v A) :
    ContDiffOn ℝ ∞ (fun x=>form (m x) (u x) (v x)) A := by
  unfold form
  exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
    ((hm i j).mul (contDiffOn_pi.mp hu i)).mul (contDiffOn_pi.mp hv j)

theorem levelPair_cd {ν : ℝ} (hν : 0<ν) {u : E→E}
    (hu : ContDiffOn ℝ ∞ u (levelDomain ν)) :
    ContDiffOn ℝ ∞ (fun x=>levelPair ν x (u x)) (levelDomain ν) := by
  unfold levelPair
  exact ContDiffOn.sum fun i _=>((rhoCov_smooth hν i).mono diff_subset).mul (contDiffOn_pi.mp hu i)

theorem psiVector_cd {ν : ℝ} : ContDiffOn ℝ ∞ psiVector (levelDomain ν) := by
  refine contDiffOn_pi.mpr fun i=>?_
  fin_cases i <;> simp [psiVector] <;> fun_prop

theorem stationaryTangentPart_cd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) (u : E) :
    ContDiffOn ℝ ∞ (fun x=>stationaryTangentPart ν x u) (levelDomain ν) := by
  have hm : ∀ i j, ContDiffOn ℝ ∞ (fun x=>reference ν x i j) (levelDomain ν) :=
    fun i j=>(contDiffOn_reference hν hν1 i j).mono diff_subset
  have ht : ContDiffOn ℝ ∞ (fun x=>tangentPart ν x u) (levelDomain ν) := by
    unfold tangentPart
    exact contDiffOn_const.sub ((levelPair_cd hν contDiffOn_const).smul (RingComparison.radial_cd hν))
  unfold stationaryTangentPart
  exact ht.sub (((form_cd hm contDiffOn_const ht).div
    (form_cd hm contDiffOn_const psiVector_cd) (fun x hx=>time_psi_ne_zero hν hν1 hx)).smul psiVector_cd)

/-- The scalar equality extends to each nonsingular toroidal level,
including the latitude poles and the horizon, by the smooth tangent
projection rather than a limiting selection of null cones. -/
theorem turning_all {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x u : E} (hx : x∈levelDomain ν)
    (hu : levelPair ν x u=0) (ht : form (reference ν x) (e 0) u=0) :
    form (scalarHessian (reference ν) (rho ν) x) u u =
      (rho ν x-1)*(turningCoefficient ν x*(u 0)^2+
        shapeCoefficient ν x*form (reference ν x) u u) := by
  let p := fun z=>stationaryTangentPart ν z u
  let f := fun z=>form (scalarHessian (reference ν) (rho ν) z) (p z) (p z)
  let h := fun z=>(rho ν z-1)*(turningCoefficient ν z*(p z 0)^2+
    shapeCoefficient ν z*form (reference ν z) (p z) (p z))
  have hp : ContDiffOn ℝ ∞ p (levelDomain ν) := stationaryTangentPart_cd hν hν1 u
  have hf : ContDiffOn ℝ ∞ f (levelDomain ν) :=
    form_cd (fun i j=>(scalarHessian_cd hν (reference_stationaryVacuum hν hν1) i j).mono
      (fun _ hz=>⟨hz.1,hz.1⟩)) hp hp
  have hg : ContDiffOn ℝ ∞ h (levelDomain ν) :=
    (((contDiffOn_rho hν).mono diff_subset).sub contDiffOn_const).mul
      (((turningCoefficient_cd hν hν1).mul ((contDiffOn_pi.mp hp 0).pow 2)).add
        ((shapeCoefficient_cd hν hν1).mul (form_cd
          (fun i j=>(contDiffOn_reference hν hν1 i j).mono diff_subset) hp hp)))
  have hd : x∈closure (slit ν) := ringRegular_closure_slit hν hx.1
  have : NeBot (𝓝[slit ν] x) := mem_closure_iff_nhdsWithin_neBot.mp hd
  have he : f x=h x := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hf.continuousOn.continuousAt ((levelDomain_open ν).mem_nhds hx)).continuousWithinAt (s:=slit ν))
      ((hg.continuousOn.continuousAt ((levelDomain_open ν).mem_nhds hx)).continuousWithinAt (s:=slit ν)) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hL : z∈levelDomain ν := ⟨hz.1,fun hc=>(u2_pos_of_slit hz).ne' ((mem_ringAxis_iff z).mp hc)⟩
    exact turning_slit hν hν1 hz (stationaryTangentPart_tangent hν hL)
      (stationaryTangentPart_stationary hν hν1 hL)
  simpa only [f,h,p,stationaryTangentPart_eq hu ht] using he

end TruthMines.Results.BlackRingRigidity.RingModel
