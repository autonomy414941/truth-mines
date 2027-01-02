/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingChartDensity
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact full determinant and spatial positive definiteness, including
the two rotational axes by density and continuity. -/

@[expose] public noncomputable section
open Set Matrix Filter Topology TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingModel

def spatialRestrict (m : Matrix I I ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  m.submatrix Fin.succ Fin.succ

def efSpatial (ν ξ η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![latLat ν ξ η,0,0,0;0,etaEtaEF ν ξ η,0,psiEtaEF ν ξ η;
     0,0,azAz ν ξ η,0;0,psiEtaEF ν ξ η,0,ringRing ν ξ η]

def spatialJac (x : E) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  ![(2/sigma0 x)*scaledDXi x j.succ,(2/sigma0 x)*scaledDEta x j.succ,
    ringOm1 x j.succ/u1 x,ringOm2 x j.succ/u2 x] i

theorem spatialJac_eq (x : E) :
    spatialJac x=spatialRestrict (levelJac x*planarJac x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spatialJac,spatialRestrict,levelJac,planarJac,Matrix.mul_apply,Fin.sum_univ_five,
      scaledDXi,scaledDEta,ringDu1,ringDu2,ringOm1,ringOm2,e,Pi.single_apply] <;> ring

theorem spatialJac_det {x : E} (hσ : 0<sigma0 x) (h1 : u1 x≠0) (h2 : u2 x≠0) :
    (spatialJac x).det= -(2/sigma0 x)^4 := by
  have hr (i : I) : (levelJac x*planarJac x) 0 i=e 0 i := by
    fin_cases i <;> simp [levelJac,planarJac,Matrix.mul_apply,Fin.sum_univ_five,e,Pi.single_apply]
  have hD : (levelJac x*planarJac x).det=(spatialRestrict (levelJac x*planarJac x)).det := by
    rw [Matrix.det_succ_row_zero]
    simp [hr,e,Fin.sum_univ_five,spatialRestrict,Fin.succAbove]
  rw [spatialJac_eq,← hD,det_mul,levelJac_det hσ,planarJac_det h1 h2]
  field_simp [hσ.ne']
  ring

theorem spatial_pullback {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈slit ν) :
    spatialRestrict (reference ν x) =
      (spatialJac x).transpose*efSpatial ν (ringXi x) (ringEta x)*spatialJac x := by
  -- The time component vanishes on the spatial subspace. The EF
  -- spatial matrix therefore uses v fixed and the unshifted angle.
  ext i j
  have hp : ((chartJac ν x).transpose*metric ν (chart ν x)*chartJac ν x) i.succ j.succ =
      reference ν x i.succ j.succ := congrArg (fun M : Matrix I I ℝ => M i.succ j.succ) (chart_pullback hν hν1 hx)
  change (reference ν x) i.succ j.succ=_
  rw [← hp,chart_pullback_expanded hν hx]
  simp [efSpatial,spatialJac,Matrix.mul_apply,Fin.sum_univ_four,e,Pi.single_apply]
  ring

theorem efSpatial_det (ν ξ η : ℝ) :
    (efSpatial ν ξ η).det=latLat ν ξ η*azAz ν ξ η*
      (ringRing ν ξ η*etaEtaEF ν ξ η-(psiEtaEF ν ξ η)^2) := by
  simp [efSpatial,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove]
  ring

theorem efSpatial_posDef {ν ξ η : ℝ} (hν : 0<ν) (hν1 : ν<1)
    (hξ₁ : -1<ξ) (hξ₂ : ξ<1) (hη : η< -1)
    (hFη : F ν η≠0) (hGη : G ν η≠0) :
    (efSpatial ν ξ η).PosDef := by
  have hR : 0<scaleSq ν := div_pos (by positivity) (sub_pos.mpr hν1)
  have hK : 0<angleScaleSq ν := by unfold angleScaleSq; positivity
  have hd : 0<ξ-η := by linarith
  have hF := F_latitude_pos hν hν1 hξ₁
  have hG := G_latitude_pos hν hν1 hξ₁ hξ₂
  have hX : 0<latLat ν ξ η := div_pos (mul_pos hR hF) (mul_pos (sq_pos_of_pos hd) hG)
  have hP : 0<azAz ν ξ η := div_pos (mul_pos (mul_pos hR hK) hG) (sq_pos_of_pos hd)
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · change (efSpatial ν ξ η)ᴴ=efSpatial ν ξ η
    ext i j
    fin_cases i <;> fin_cases j <;> simp [efSpatial,conjTranspose_apply]
  · intro v hv
    have he : star v ⬝ᵥ (efSpatial ν ξ η *ᵥ v) =
        latLat ν ξ η*v 0^2+azAz ν ξ η*v 2^2+
          (etaEtaEF ν ξ η*v 1^2+2*psiEtaEF ν ξ η*v 1*v 3+ringRing ν ξ η*v 3^2) := by
      simp [efSpatial,dotProduct,mulVec,Fin.sum_univ_four]
      ring
    rw [he]
    by_cases h : v 1≠0 ∨ v 3≠0
    · exact add_pos_of_nonneg_of_pos (by positivity) (ef_spatial_block_pos hν hν1 hξ₁ hξ₂ hη hFη hGη h)
    · push_neg at h
      rw [h.1,h.2]
      simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,add_zero]
      by_cases h0 : v 0=0
      · have h2 : v 2≠0 := by
          intro h2
          apply hv
          funext i
          fin_cases i <;> simp [h0,h.1,h2,h.2]
        rw [h0,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add]
        exact mul_pos hP (sq_pos_of_ne_zero h2)
      · exact add_pos_of_pos_of_nonneg (mul_pos hX (sq_pos_of_ne_zero h0)) (by positivity)

theorem reference_spatial_posDef_slit {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈slit ν) : (spatialRestrict (reference ν x)).PosDef := by
  rw [spatial_pullback hν hν1 hx]
  obtain ⟨hξ₁,hξ₂⟩ := strict_latitude hx
  have hη := strict_eta hx
  have hb := chart_mapsTo hν hν1 hx
  have hGη : G ν (ringEta x)≠0 := hb.2.2.2.1
  have hP := efSpatial_posDef hν hν1 hξ₁ hξ₂ hη hx.2.2.2.2 hGη
  have hd : (spatialJac x).det≠0 := by
    rw [spatialJac_det hx.1 (u1_pos_of_slit hx).ne' (u2_pos_of_slit hx).ne']
    exact neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero (by norm_num) (show 0<sigma0 x from hx.1).ne'))
  simpa using hP.conjTranspose_mul_mul_same (B := spatialJac x)
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det (spatialJac x)).mpr (isUnit_iff_ne_zero.mpr hd)))

theorem spatial_det_slit {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈slit ν) :
    (spatialRestrict (reference ν x)).det =
      -rawF ν (ringXi x)*detPositivePoly ν (ringXi x) (ringEta x)/
        ((1-ν)^8*(ringEta x-1)) := by
  have hσ : 0<sigma0 x := hx.1
  obtain ⟨hξ₁,hξ₂⟩ := strict_latitude hx
  have hη := strict_eta hx
  have hF := (F_latitude_pos hν hν1 hξ₁).ne'
  have hG := (G_latitude_pos hν hν1 hξ₁ hξ₂).ne'
  have hb := chart_mapsTo hν hν1 hx
  have hGη : G ν (ringEta x)≠0 := hb.2.2.2.1
  have hD : ringXi x-ringEta x≠0 := (by linarith : 0<ringXi x-ringEta x).ne'
  rw [spatial_pullback hν hν1 hx,det_mul,det_mul,det_transpose,
    spatialJac_det hσ (u1_pos_of_slit hx).ne' (u2_pos_of_slit hx).ne',
    efSpatial_det,ef_spatial_block_det_factor hν hν1 hF hx.2.2.2.2 hGη hD hη]
  unfold latLat azAz scaleSq angleScaleSq
  rw [F_raw,ringXi_eta_diff]
  field_simp [hσ.ne',(sub_pos.mpr hν1).ne',hG,show (1+ν^2)≠0 by positivity,
    show ringEta x-1≠0 by linarith]

/-- Extension of a scalar equality from the actual dense slit. -/
theorem extend_slit_eq {ν : ℝ} (hν : 0<ν) {f g : E → ℝ}
    (hf : ContinuousOn f ringRegular) (hg : ContinuousOn g ringRegular)
    (h : ∀ x∈slit ν, f x=g x) {x : E} (hx : x∈ringRegular) : f x=g x := by
  have hd : x∈closure (slit ν) := ringRegular_closure_slit hν hx
  have hnb : NeBot (𝓝[slit ν] x) := mem_closure_iff_nhdsWithin_neBot.mp hd
  letI := hnb
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hf.continuousAt (ringRegular_open.mem_nhds hx)).continuousWithinAt (s := slit ν))
    ((hg.continuousAt (ringRegular_open.mem_nhds hx)).continuousWithinAt (s := slit ν)) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact h z hz

theorem reference_det {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈ringRegular) :
    (reference ν x).det= -(rawF ν (ringXi x))^2/(1-ν)^4 := by
  have hraw : ContinuousOn (fun x => rawF ν (ringXi x)) ringRegular := by
    unfold rawF
    exact (continuousOn_const.add (continuousOn_const.mul contDiffOn_ringXi.continuousOn)).add continuousOn_const
  exact extend_slit_eq hν (Coordinate.smooth_det (contDiffOn_reference hν hν1)).continuousOn
    ((hraw.pow 2).neg.div_const _) (fun x hx => reference_det_slit hν hν1 hx) hx

theorem reference_det_neg {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈ringRegular) :
    (reference ν x).det<0 := by
  rw [reference_det hν hν1 hx]
  have hf : 0<rawF ν (ringXi x) :=
    (sq_pos_of_pos (sub_pos.mpr hν1)).trans_le (ring_fx_bounds hν hx).1
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hf)) (pow_pos (sub_pos.mpr hν1) _)

theorem reference_spatial_det {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈ringRegular) :
    (spatialRestrict (reference ν x)).det =
      -rawF ν (ringXi x)*detPositivePoly ν (ringXi x) (ringEta x)/
        ((1-ν)^8*(ringEta x-1)) := by
  have hξ := contDiffOn_ringXi.continuousOn
  have hη := contDiffOn_ringEta.continuousOn
  have hRaw : ContinuousOn (fun x => rawF ν (ringXi x)) ringRegular := by
    unfold rawF
    fun_prop
  have hPoly : ContinuousOn (fun x => detPositivePoly ν (ringXi x) (ringEta x)) ringRegular := by
    unfold detPositivePoly
    fun_prop
  have hDen : ∀ x∈ringRegular, (1-ν)^8*(ringEta x-1)≠0 := by
    intro x hx
    exact mul_ne_zero (pow_ne_zero _ (sub_pos.mpr hν1).ne') (by
      have h := ringEta_le_neg_one hx
      linarith)
  have hsp : ∀ i j, ContDiffOn ℝ ∞ (fun x => spatialRestrict (reference ν x) i j) ringRegular :=
    fun i j => contDiffOn_reference hν hν1 i.succ j.succ
  exact extend_slit_eq hν (Coordinate.smooth_det hsp).continuousOn
    ((hRaw.neg.mul hPoly).div (continuousOn_const.mul (hη.sub continuousOn_const)) hDen)
    (fun x hx => spatial_det_slit hν hν1 hx) hx

theorem reference_spatial_det_pos {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈ringRegular) :
    0<(spatialRestrict (reference ν x)).det := by
  have hraw : 0<rawF ν (ringXi x) :=
    (sq_pos_of_pos (sub_pos.mpr hν1)).trans_le (ring_fx_bounds hν hx).1
  have hξ := ringXi_bounds hx
  have hη := ringEta_le_neg_one hx
  rw [reference_spatial_det hν hν1 hx]
  exact div_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hraw) (detPositivePoly_pos hν hν1 hξ.1 hξ.2 hη))
    (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hν1) _) (by linarith))

theorem reference_spatial_posDef {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈ringRegular) :
    (spatialRestrict (reference ν x)).PosDef := by
  have hHerm : (spatialRestrict (reference ν x)).IsHermitian := by
    change (spatialRestrict (reference ν x))ᴴ=spatialRestrict (reference ν x)
    ext i j
    have hsym := reference_symmetric ν x
    simpa [spatialRestrict,conjTranspose_apply] using congrArg (fun M : Matrix I I ℝ => M i.succ j.succ) hsym
  have hPS : (spatialRestrict (reference ν x)).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
    intro v
    let f : E → ℝ := fun y => star v ⬝ᵥ (spatialRestrict (reference ν y) *ᵥ v)
    have hf : ContinuousOn f ringRegular := by
      unfold f dotProduct mulVec
      apply continuousOn_finsetSum _ _
      intro i hi
      apply continuousOn_const.mul
      apply continuousOn_finsetSum _ _
      intro j hj
      exact (contDiffOn_reference hν hν1 i.succ j.succ).continuousOn.mul continuousOn_const
    have hd := ringRegular_closure_slit hν hx
    let : NeBot (𝓝[slit ν] x) := mem_closure_iff_nhdsWithin_neBot.mp hd
    have hp : ∀ᶠ y in 𝓝[slit ν] x, (0:ℝ)≤f y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (reference_spatial_posDef_slit hν hν1 hy).posSemidef.dotProduct_mulVec_nonneg v
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hf.continuousAt (ringRegular_open.mem_nhds hx)).continuousWithinAt.tendsto) hp
  exact hPS.posDef_iff_det_ne_zero.mpr (reference_spatial_det_pos hν hν1 hx).ne'

theorem reference_spatial {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈ringRegular)
    (u : E) (hu0 : u 0=0) (hu : u≠0) : 0<form (reference ν x) u u := by
  let v : Fin 4 → ℝ := fun i => u i.succ
  have hv : v≠0 := by
    intro h
    apply hu
    ext i
    fin_cases i
    · exact hu0
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
  have he : form (reference ν x) u u=star v ⬝ᵥ (spatialRestrict (reference ν x) *ᵥ v) := by
    simp [form,spatialRestrict,dotProduct,mulVec,v,Fin.sum_univ_five,Fin.sum_univ_four,hu0]
    ring
  rw [he]
  exact (reference_spatial_posDef hν hν1 hx).dotProduct_mulVec_pos hv

end TruthMines.Results.BlackRingRigidity.RingModel
