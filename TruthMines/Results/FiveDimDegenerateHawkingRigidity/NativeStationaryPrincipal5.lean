/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostMetricSmooth5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveGauge5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Exact inverse quadratic form under any invertible covector
congruence, with the forward Jacobian (not its transpose) carrying
the primal tangent directions. -/
lemma inverse_quadratic_congruence5 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M J : Matrix ι ι ℝ) (hM : M.det≠0) (hJ : J.det≠0) (v : ι→ℝ) :
    (J.transpose *ᵥ v) ⬝ᵥ ((J.transpose*M*J)⁻¹ *ᵥ (J.transpose *ᵥ v))=
      v ⬝ᵥ (M⁻¹ *ᵥ v) := by
  let N:=J.transpose*M*J
  have hn : N.det≠0 := by
    unfold N
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ hM) hJ
  have hvec : N *ᵥ (J⁻¹ *ᵥ (M⁻¹ *ᵥ v))=J.transpose *ᵥ v := by
    unfold N
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    rw [show J.transpose*M*J*J⁻¹*M⁻¹=J.transpose from by
      rw [Matrix.mul_assoc (J.transpose*M),Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ),
        Matrix.mul_one,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),Matrix.mul_one]]
  have he := congrArg N⁻¹.mulVec hvec
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec] at he
  change (J.transpose *ᵥ v) ⬝ᵥ (N⁻¹ *ᵥ (J.transpose *ᵥ v))=_
  rw [←he,dotProduct_comm,Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ),Matrix.one_mulVec]

lemma stationaryChart_time_zero5 (Ω₁ Ω₂ : ℝ) {x : Vec5} (ht : x 0=0) :
    stationaryChart5 Ω₁ Ω₂ x=x := by
  unfold stationaryChart5
  rw [ht,zero_mul,zero_mul,rotT2_4_zero,←ht,embed4_5_proj4]

lemma stationaryChart_deriv_spatial_zero5 (Ω₁ Ω₂ : ℝ) {x : Vec5} (ht : x 0=0) (i : Fin 4) :
    fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x (basisVec5 i.succ)=basisVec5 i.succ := by
  let v:=basisVec5 i.succ
  have hv : v 0=0 := by
    unfold v basisVec5
    simp [EuclideanSpace.single,Fin.succ_ne_zero]
  have hd : DifferentiableAt ℝ (stationaryChart5 Ω₁ Ω₂) x :=
    (stationaryChart5_smooth Ω₁ Ω₂).contDiffAt.differentiableAt (by simp)
  have h : HasFDerivAt (stationaryChart5 Ω₁ Ω₂) (fderiv ℝ (stationaryChart5 Ω₁ Ω₂) x) (x+(0:ℝ) • v) := by
    simpa only [zero_smul,add_zero] using hd.hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ=>x+t • v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have he : (fun t : ℝ=>stationaryChart5 Ω₁ Ω₂ (x+t • v))=(fun t : ℝ=>x+t • v) := by
    funext t
    apply stationaryChart_time_zero5
    simp [PiLp.add_apply,PiLp.smul_apply,ht,hv]
  have hh := h.comp_hasDerivAt 0 hpath
  change HasDerivAt (fun t=>stationaryChart5 Ω₁ Ω₂ (x+t • v)) _ 0 at hh
  rw [he] at hh
  have hv' := hh.unique hpath
  exact hv'

def nativeOriginalStationaryCovector5 (Ω₁ Ω₂ : ℝ) (x : Vec5) (η : Vec4) : Vec5 :=
  embed4_5 (-(∑ p : Fin 4,η p*stationaryTorusGen4 Ω₁ Ω₂ (proj4 x) p)) η

lemma stationaryChartJac_covector5 (Ω₁ Ω₂ : ℝ) {x : Vec5} (ht : x 0=0) (η : Vec4) :
    (jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x).transpose *ᵥ
      (fun i=>nativeOriginalStationaryCovector5 Ω₁ Ω₂ x η i)=fun i=>embed4_5 0 η i := by
  let F:=stationaryChart5 Ω₁ Ω₂
  let J:=jacobianMat5 F x
  have hd : DifferentiableAt ℝ F x := (stationaryChart5_smooth Ω₁ Ω₂).contDiffAt.differentiableAt (by simp)
  have hJ (i j : Fin 5) : J i j=(fderiv ℝ F x (basisVec5 j)) i := by
    unfold J jacobianMat5 Coordinate.jacobian Coordinate.partialAlong
    change fderiv ℝ ((proj5CLM i : Vec5→ℝ) ∘ F) x (basisVec5 j)=_
    rw [fderiv_comp x (proj5CLM i).differentiableAt hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
    rfl
  have hF : F x=x := stationaryChart_time_zero5 Ω₁ Ω₂ ht
  funext i
  change ∑ j,J j i*nativeOriginalStationaryCovector5 Ω₁ Ω₂ x η j=embed4_5 0 η i
  refine Fin.cases ?_ (fun i=>?_) i
  · simp_rw [hJ,show fderiv ℝ F x (basisVec5 0)=stationaryGen5 Ω₁ Ω₂ (F x) from
      stationaryChart5_push_time Ω₁ Ω₂ x,hF]
    unfold nativeOriginalStationaryCovector5 stationaryGen5 stationaryTorusGen4
      horizonNullGen5 torusGen1_5 torusGen2_5
    simp only [Fin.sum_univ_five,Fin.sum_univ_four]
    simp [embed4_5,mkVec5,mkVec4,basisVec5,EuclideanSpace.single,proj4]
    ring
  · have hh : fderiv ℝ F x (basisVec5 i.succ)=basisVec5 i.succ := stationaryChart_deriv_spatial_zero5 Ω₁ Ω₂ ht i
    simp_rw [hJ,hh]
    have he (j : Fin 5) : basisVec5 i.succ j=if j=i.succ then 1 else 0 := by
      simp [basisVec5,EuclideanSpace.single]
    simp_rw [he,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    unfold nativeOriginalStationaryCovector5
    fin_cases i <;> rfl

/-- The true stationary spatial principal symbol equals the inverse
quadratic form of the smooth calibrated boost. No assumption that
stationary axial directions are null or vanish is made. -/
theorem nativeStationaryPrincipal_boost5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {x : Vec5} (hx : x∈S.collarDomain5) (ht : x 0=0) (hρ : calR5 S g x≠0) (η : Vec4) :
    let G:=stationaryChartMetric5 Ω₁ Ω₂ g
    let ξ:=fun i=>embed4_5 0 η i
    let ζ:=(nativeBoostFrameMatrix5 S g x).transpose *ᵥ (fun i=>nativeOriginalStationaryCovector5 Ω₁ Ω₂ x η i)
    ξ ⬝ᵥ ((G x)⁻¹ *ᵥ ξ)=ζ ⬝ᵥ ((nativeBoostMetricExtension5 S g A B x)⁻¹ *ᵥ ζ) := by
  intro G ξ ζ
  let F:=stationaryChart5 Ω₁ Ω₂
  let J:=jacobianMat5 F x
  let P:=nativeBoostFrameMatrix5 S g x
  let v:=fun i=>nativeOriginalStationaryCovector5 Ω₁ Ω₂ x η i
  have hF : F x=x := stationaryChart_time_zero5 Ω₁ Ω₂ ht
  have hG : G x=J.transpose*g x*J := by
    unfold G stationaryChartMetric5 pullbackSym2_5 J F
    rw [stationaryChart_time_zero5 Ω₁ Ω₂ ht]
  have hP : (nativeBoostMetricExtension5 S g A B x)=P.transpose*g x*P :=
    nativeBoostMetricExtension_eq5 D hA hB hx hρ
  have hdg : (g x).det≠0 := (D.vacuum.lorentzian x hx).det_neg.ne
  have hdP : P.det≠0 := by
    unfold P
    rw [nativeBoostFrame_det5 S g hx hρ]
    exact (collingFactor5_pos S g x).ne'
  have hdJ : J.det≠0 := by
    have hd := ((stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂).lorentzian x hx).det_neg.ne
    change (G x).det≠0 at hd
    rw [hG,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at hd
    exact (mul_ne_zero_iff.mp hd).2
  have hξ : J.transpose *ᵥ v=ξ := stationaryChartJac_covector5 Ω₁ Ω₂ ht η
  rw [hG,hP,←hξ]
  exact (inverse_quadratic_congruence5 (g x) J hdg hdJ v).trans
    (inverse_quadratic_congruence5 (g x) P hdg hdP v).symm

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
