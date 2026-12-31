/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ReferenceSpatial
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact squared normal and ingoing time component of the fixed
Cartesian reference metric. The horizon pole cancels, leaving the
strictly positive normal slope on the actual toroidal null horizon. -/

@[expose] public noncomputable section
open Set Matrix Filter Topology TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingModel

theorem rho_eta_product {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈ringRegular) :
    ν*ringEta x*rho ν x= -1 := by
  have hσ : 0<sigma0 x := hx
  unfold ringEta rho
  field_simp [hν.ne',hσ.ne',(sum_u_add_one_pos x).ne']

theorem D_rho_eta {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈ringRegular) (i : I) :
    D i (rho ν) x= D i ringEta x/(ν*(ringEta x)^2) := by
  have hρ := (rho_pos_iff hν x).mpr hx
  have hη₀ : ringEta x≠0 := by linarith [ringEta_le_neg_one hx]
  have hEta := (contDiffOn_ringEta.contDiffAt (ringRegular_open.mem_nhds hx)).differentiableAt (by simp)
  have hR := ((contDiffOn_rho hν).contDiffAt (ringRegular_open.mem_nhds hx)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun _ : E => ν) x := differentiableAt_const _
  have hE : DifferentiableAt ℝ (fun y => ν*ringEta y) x := hEta.const_mul _
  have he : (fun y => ν*ringEta y*rho ν y) =ᶠ[𝓝 x] (fun _ => (-1:ℝ)) := by
    filter_upwards [ringRegular_open.mem_nhds hx] with y hy
    exact rho_eta_product hν hy
  have hz := Coordinate.partialAlong_congr_nhds e he i
  rw [Coordinate.partialAlong_const,Coordinate.partialAlong_mul e hE hR,
    Coordinate.partialAlong_mul e hc hEta,Coordinate.partialAlong_const,zero_mul,zero_add] at hz
  change ν*D i ringEta x*rho ν x+ν*ringEta x*D i (rho ν) x=0 at hz
  have hproduct := rho_eta_product hν hx
  apply (eq_div_iff (mul_ne_zero hν.ne' (pow_ne_zero _ hη₀))).mpr
  linear_combination ringEta x*hz-D i ringEta x*hproduct

theorem form_dot (m : Matrix I I ℝ) (u v : E) :
    form m u v=u ⬝ᵥ (m *ᵥ v) := by
  simp only [form,mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem inverse_pullback (J G : Matrix I I ℝ) (hJ : J.det≠0) (p q : E) :
    form (Jᵀ*G*J)⁻¹ (Jᵀ *ᵥ p) (Jᵀ *ᵥ q)=form G⁻¹ p q := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have ht : IsUnit Jᵀ.det := by rwa [det_transpose]
  have h : J*(Jᵀ*G*J)⁻¹*Jᵀ=G⁻¹ := by
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,mul_nonsing_inv_cancel_left _ _ hu,
      Matrix.mul_assoc,nonsing_inv_mul _ ht,mul_one]
  conv_rhs => rw [← h]
  rw [form_dot,form_dot,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec p,
    mulVec_transpose J p]

def rhoCov (ν : ℝ) (x : E) : E := fun i => D i (rho ν) x

def normalSlope (ν : ℝ) (x : E) : ℝ :=
    (1/(ν*(ringEta x)^2))^2*(ringXi x-ringEta x)^2*((ringEta x)^2-1)/
      (rho ν x*scaleSq ν*F ν (ringXi x))

def normalTime (ν : ℝ) (x : E) : ℝ :=
    Real.sqrt (2/(1-ν))*ν^3*(ringEta x+1)*(ringXi x-ringEta x)^2*(1-(ringEta x)^2)/
      ((1-ν)^2*scaleSq ν*F ν (ringXi x)) * (1/(ν*(ringEta x)^2))

theorem rhoCov_chart {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈slit ν) :
    rhoCov ν x=(chartJac ν x).transpose *ᵥ ((1/(ν*(ringEta x)^2)) • e 2) := by
  ext i
  unfold rhoCov
  rw [D_rho_eta hν hx.1]
  obtain ⟨_,_,hJ,_,_⟩ := chartJac_entry hν hx i
  rw [D_ringEta hx.1]
  simp [Matrix.mulVec,dotProduct,e,Fin.sum_univ_five,hJ]
  ring

theorem timeCov_chart {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈slit ν) :
    e 0=(chartJac ν x).transpose *ᵥ (e 0-efBt ν (ringEta x) • e 2) := by
  ext i
  obtain ⟨hJ0,_,hJ2,_,_⟩ := chartJac_entry hν hx i
  simp [Matrix.mulVec,dotProduct,e,Fin.sum_univ_five,hJ0,hJ2]
  ring

theorem canonical_inv_radial {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {y : E} (hy : y∈belt ν) :
    (metric ν y)⁻¹ 2 2=(radialRadial ν (y 1) (y 2))⁻¹ := by
  have h := invTable_value hν hν1 hy 2 2
  have ht := table_value ν y 2 2
  change (exprY ν).value y=radialRadial ν (y 1) (y 2) at ht
  change ((exprY ν)⁻¹).value y=(metric ν y)⁻¹ 2 2 at h
  rw [RationalExpr.value_inv,ht] at h
  exact h.symm

theorem canonical_inv_time_radial {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {y : E} (hy : y∈belt ν) : (metric ν y)⁻¹ 0 2=0 := by
  have h := invTable_value hν hν1 hy 0 2
  simpa [invTable,sparse] using h.symm

theorem normalNorm_slit {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈slit ν) :
    form (reference ν x)⁻¹ (rhoCov ν x) (rhoCov ν x) =
      (rho ν x-1)*normalSlope ν x := by
  have hJ : (chartJac ν x).det≠0 := by
    rw [chartJac_det hν hx]
    exact neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero (by norm_num) (show 0<sigma0 x from hx.1).ne'))
  rw [← chart_pullback hν hν1 hx,rhoCov_chart hν hx,inverse_pullback _ _ hJ]
  unfold form
  simp [e,Fin.sum_univ_five,canonical_inv_radial hν hν1 (chart_mapsTo hν hν1 hx)]
  rw [show chart ν x 1=ringXi x from rfl,show chart ν x 2=ringEta x from rfl]
  have hprod := rho_eta_product hν hx.1
  have hρ : 0<rho ν x := (rho_pos_iff hν x).mpr hx.1
  have hη := strict_eta hx
  have hF := (F_latitude_pos hν hν1 (strict_latitude hx).1).ne'
  have hR : scaleSq ν≠0 := (nonzero_scales hν hν1).1
  have hd : ringXi x-ringEta x≠0 := (by linarith [(strict_latitude hx).1] : 0<ringXi x-ringEta x).ne'
  have hh : 1+ν*ringEta x=(rho ν x-1)/rho ν x := by
    apply (eq_div_iff hρ.ne').mpr
    linear_combination hprod
  unfold radialRadial normalSlope G
  rw [hh]
  field_simp [hν.ne',hρ.ne',hF,hR,hd,show ringEta x≠0 by linarith]
  ring

theorem normalTime_slit {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈slit ν) :
    form (reference ν x)⁻¹ (e 0) (rhoCov ν x)=normalTime ν x := by
  have hJ : (chartJac ν x).det≠0 := by
    rw [chartJac_det hν hx]
    exact neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero (by norm_num) (show 0<sigma0 x from hx.1).ne'))
  rw [← chart_pullback hν hν1 hx,timeCov_chart hν hx,rhoCov_chart hν hx,inverse_pullback _ _ hJ]
  unfold form
  simp [e,Fin.sum_univ_five,canonical_inv_radial hν hν1 (chart_mapsTo hν hν1 hx),
    canonical_inv_time_radial hν hν1 (chart_mapsTo hν hν1 hx)]
  rw [show chart ν x 1=ringXi x from rfl,show chart ν x 2=ringEta x from rfl]
  have hF := (F_latitude_pos hν hν1 (strict_latitude hx).1).ne'
  have hR : scaleSq ν≠0 := (nonzero_scales hν hν1).1
  have hd : ringXi x-ringEta x≠0 := (by linarith [(strict_latitude hx).1,strict_eta hx] : 0<ringXi x-ringEta x).ne'
  unfold normalTime radialRadial efBt G
  have hη' : 1+ringEta x*ν≠0 := by simpa [mul_comm] using hx.2.2.2.1
  field_simp [hν.ne',hF,hR,hd,hx.2.2.2.1,hη',(sub_pos.mpr hν1).ne',(sub_neg.mpr hν1).ne,
    show ringEta x≠0 by linarith [strict_eta hx]]
  ring

theorem rhoCov_smooth {ν : ℝ} (hν : 0<ν) (i : I) :
    ContDiffOn ℝ ∞ (fun x => rhoCov ν x i) ringRegular :=
  ((contDiffOn_rho hν).fderiv_of_isOpen ringRegular_open (by simp)).clm_apply contDiffOn_const

theorem ref_inv_form_cont {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {p q : E → E} (hp : ∀ i, ContDiffOn ℝ ∞ (fun x => p x i) ringRegular)
    (hq : ∀ i, ContDiffOn ℝ ∞ (fun x => q x i) ringRegular) :
    ContinuousOn (fun x => form (reference ν x)⁻¹ (p x) (q x)) ringRegular := by
  have hs : ContDiffOn ℝ ∞ (fun x => form (reference ν x)⁻¹ (p x) (q x)) ringRegular := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact ((Coordinate.smooth_inv (contDiffOn_reference hν hν1)
      (fun x hx => (reference_det_neg hν hν1 hx).ne) i j).mul (hp i)).mul (hq j)
  exact hs.continuousOn

private theorem F_ref_pos {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈ringRegular) :
    0<F ν (ringXi x) := by
  rw [F_raw]
  exact div_pos ((sq_pos_of_pos (sub_pos.mpr hν1)).trans_le (ring_fx_bounds hν hx).1) (by positivity)

theorem normalSlope_cont {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ContinuousOn (normalSlope ν) ringRegular := by
  have hρ := (contDiffOn_rho hν).continuousOn
  have hξ := contDiffOn_ringXi.continuousOn
  have hη := contDiffOn_ringEta.continuousOn
  have hηn (x : E) (hx : x∈ringRegular) : ringEta x≠0 := by linarith [ringEta_le_neg_one hx]
  have hScale : 0<scaleSq ν := div_pos (by positivity) (sub_pos.mpr hν1)
  have hN (x : E) (hx : x∈ringRegular) : ν*(ringEta x)^2≠0 :=
    mul_ne_zero hν.ne' (pow_ne_zero _ (hηn x hx))
  have hDen (x : E) (hx : x∈ringRegular) : rho ν x*scaleSq ν*F ν (ringXi x)≠0 :=
    mul_ne_zero (mul_ne_zero ((rho_pos_iff hν x).mpr hx).ne' hScale.ne') (F_ref_pos hν hν1 hx).ne'
  have hF : ContinuousOn (fun x => F ν (ringXi x)) ringRegular := by unfold F; fun_prop
  unfold normalSlope
  exact (((continuousOn_const.div (continuousOn_const.mul (hη.pow 2)) hN).pow 2).mul
    ((hξ.sub hη).pow 2)).mul ((hη.pow 2).sub continuousOn_const) |>.div ((hρ.mul continuousOn_const).mul hF) hDen

theorem normalTime_cont {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) :
    ContinuousOn (normalTime ν) ringRegular := by
  have hξ := contDiffOn_ringXi.continuousOn
  have hη := contDiffOn_ringEta.continuousOn
  have hηn (x : E) (hx : x∈ringRegular) : ringEta x≠0 := by linarith [ringEta_le_neg_one hx]
  have hScale : 0<scaleSq ν := div_pos (by positivity) (sub_pos.mpr hν1)
  have hN (x : E) (hx : x∈ringRegular) : ν*(ringEta x)^2≠0 :=
    mul_ne_zero hν.ne' (pow_ne_zero _ (hηn x hx))
  have hDen (x : E) (hx : x∈ringRegular) : (1-ν)^2*scaleSq ν*F ν (ringXi x)≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_pos.mpr hν1).ne') hScale.ne') (F_ref_pos hν hν1 hx).ne'
  have hF : ContinuousOn (fun x => F ν (ringXi x)) ringRegular := by unfold F; fun_prop
  unfold normalTime
  exact (((continuousOn_const.mul (hη.add continuousOn_const)).mul ((hξ.sub hη).pow 2)).mul
    (continuousOn_const.sub (hη.pow 2)) |>.div (continuousOn_const.mul hF) hDen).mul
      (continuousOn_const.div (continuousOn_const.mul (hη.pow 2)) hN)

theorem reference_normalNorm {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈ringRegular) :
    form (reference ν x)⁻¹ (rhoCov ν x) (rhoCov ν x) =
      (rho ν x-1)*normalSlope ν x :=
  extend_slit_eq hν (ref_inv_form_cont hν hν1 (rhoCov_smooth hν) (rhoCov_smooth hν))
    (((contDiffOn_rho hν).continuousOn.sub continuousOn_const).mul (normalSlope_cont hν hν1))
    (fun x hx => normalNorm_slit hν hν1 hx) hx

theorem reference_normalTime {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈ringRegular) :
    form (reference ν x)⁻¹ (e 0) (rhoCov ν x)=normalTime ν x :=
  extend_slit_eq hν (ref_inv_form_cont hν hν1 (p:=fun _=>e 0) (q:=rhoCov ν) (fun _ => contDiffOn_const) (rhoCov_smooth hν))
    (normalTime_cont hν hν1) (fun x hx => normalTime_slit hν hν1 hx) hx

theorem reference_null {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : rho ν x=1) :
    form (reference ν x)⁻¹ (rhoCov ν x) (rhoCov ν x)=0 := by
  have hr : x∈ringRegular := (rho_pos_iff hν x).mp (by rw [hx]; norm_num)
  rw [reference_normalNorm hν hν1 hr,hx,sub_self,zero_mul]

theorem eta_horizon {ν : ℝ} (hν : 0<ν) {x : E} (hx : rho ν x=1) :
    ringEta x= -1/ν := by
  have hr : x∈ringRegular := (rho_pos_iff hν x).mp (by rw [hx]; norm_num)
  have h := rho_eta_product hν hr
  rw [hx,mul_one] at h
  apply (eq_div_iff hν.ne').mpr
  linarith

theorem normalSlope_horizon_pos {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : rho ν x=1) :
    0<normalSlope ν x := by
  have hr : x∈ringRegular := (rho_pos_iff hν x).mp (by rw [hx]; norm_num)
  have hη : ringEta x< -1 := by
    rw [eta_horizon hν hx]
    exact (div_lt_iff₀ hν).mpr (by linarith)
  have hξ := ringXi_bounds hr
  have hdelta : 0<ringXi x-ringEta x := by linarith [hξ.1]
  have hηn : ringEta x≠0 := by linarith
  have hηs : 0<(ringEta x)^2-1 := by nlinarith [mul_pos (by linarith : 0< -1-ringEta x) (by linarith : 0<1-ringEta x)]
  have hScale : 0<scaleSq ν := div_pos (by positivity) (sub_pos.mpr hν1)
  unfold normalSlope
  rw [hx]
  exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (one_div_ne_zero (mul_ne_zero hν.ne'
    (pow_ne_zero _ hηn)))) (sq_pos_of_pos hdelta)) hηs)
    (mul_pos (mul_pos zero_lt_one hScale) (F_ref_pos hν hν1 hr))

theorem normalTime_horizon_pos {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : rho ν x=1) :
    0<normalTime ν x := by
  have hr : x∈ringRegular := (rho_pos_iff hν x).mp (by rw [hx]; norm_num)
  have hη : ringEta x< -1 := by
    rw [eta_horizon hν hx]
    exact (div_lt_iff₀ hν).mpr (by linarith)
  have hξ := ringXi_bounds hr
  have hdelta : 0<ringXi x-ringEta x := by linarith [hξ.1]
  have hηa : ringEta x+1<0 := by linarith
  have hηb : 1-(ringEta x)^2<0 := by nlinarith [mul_pos (by linarith : 0< -1-ringEta x) (by linarith : 0<1-ringEta x)]
  have hScale : 0<scaleSq ν := div_pos (by positivity) (sub_pos.mpr hν1)
  unfold normalTime
  exact mul_pos
    (div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (Real.sqrt_pos_of_pos (by positivity : 0<2/(1-ν))) (pow_pos hν _)) hηa)
      (sq_pos_of_pos hdelta)) hηb)
      (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hν1)) hScale) (F_ref_pos hν hν1 hr)))
    (one_div_pos.mpr (mul_pos hν (sq_pos_of_ne_zero (by linarith))))

end TruthMines.Results.BlackRingRigidity.RingModel
