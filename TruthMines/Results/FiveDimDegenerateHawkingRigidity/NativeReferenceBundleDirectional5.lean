/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceDerivativeMatrix5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeTensorFibre5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleLieCommutator5
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

/-- Exact normalized stationary inverse metric expressed through
the actual reference derivative frame. -/
theorem nativeReferencePrincipal_matrix_transfer5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {x : Vec5} (hx : x∈nativeNonzeroCalibratedDomain5 S g) (ht : x 0=0) :
    let G:=stationaryChartMetric5 Ω₁ Ω₂ g
    let Q:=nativeReferenceDerivativeMatrix5 S g Ω₁ Ω₂ (proj4 x)
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B) x
    Q*H*Q.transpose=(collingFactor5 S g x/collingPosConst5 S g) • (G x)⁻¹ := by
  intro G Q H
  let C:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x
  let R:=nativeReferenceChangeMatrix5 S x
  let M:=nativeBoostMetricExtension5 S g A B x
  have hQ : Q*R=C := nativeReferenceDerivativeMatrix_factor5 D hx.1 ht
  have hC : C.transpose*G x*C=M := by
    have he:=nativeStationaryBoost_metric5 D hx.1
    rw [stationaryChart_time_zero5 Ω₁ Ω₂ ht] at he
    exact he.trans (nativeBoostMetricExtension_eq5 D hA hB hx.1 hx.2).symm
  have hdg : (G x).det≠0 := ((stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂).lorentzian x hx.1).det_neg.ne
  have hdC : C.det≠0 := nativeStationaryBoost_det_ne5 D hx
  have he := nativeFrameInverse_congruence5 (G x) C hdg hdC
  rw [hC] at he
  change Q*(R*((collingFactor5 S g x/collingPosConst5 S g) • M⁻¹)*R.transpose)*Q.transpose=_
  calc
    _ = (collingFactor5 S g x/collingPosConst5 S g) • ((Q*R)*M⁻¹*(Q*R).transpose) := by
      rw [Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      noncomm_ring
    _ = _ := by rw [hQ,he]

def nativeReferenceBase4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (i : Fin 5) (X : Vec4) : Vec4 :=
  proj4 (nativeReferenceDerivativeCLM5 S g a b X (basisVec5 i))

def nativeReferenceSpin4 {n : ℕ} (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (i : Fin 5) (X : Vec4) : NativeTensorFibre5 n→L[ℝ]NativeTensorFibre5 n :=
  nativeReferenceDerivativeMatrix5 S g a b X 0 i • nativeTensorSlotCLM5 (nativeRotationGenerator5 a b)

lemma nativeReferenceSpin_skew4 {n : ℕ} (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (i : Fin 5) (X : Vec4) (u v : NativeTensorFibre5 n) :
    ⟪nativeReferenceSpin4 S g a b i X u,v⟫_ℝ+⟪u,nativeReferenceSpin4 S g a b i X v⟫_ℝ=0 := by
  unfold nativeReferenceSpin4
  simp only [_root_.smul_apply,real_inner_smul_left,real_inner_smul_right,←mul_add,
    nativeTensorSlotCLM_rotation_skew5 a b u v,mul_zero]

lemma nativeReferenceBase_succ_entry4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (i : Fin 5) (X : Vec4) (j : Fin 4) :
    nativeReferenceBase4 S g a b i X j=nativeReferenceDerivativeMatrix5 S g a b X j.succ i := by
  fin_cases j <;> rfl

lemma nativeReferenceDerivativeMatrix_time_entry5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) (X : Vec4) (i : Fin 5) :
    nativeReferenceDerivativeMatrix5 S g a b X 0 i=(basisVec5 i) 0/calR4 S g X := by
  unfold nativeReferenceDerivativeMatrix5 nativeFrameMatrix5
  rw [nativeReferenceDerivativeCLM_apply5,embed4_5_zero]

lemma nativeTensorFibre_fderiv_apply5 {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E→NativeTensorFibre5 n} {x : E} (hf : DifferentiableAt ℝ f x) (v : E)
    (p : NativeTensorIndex5 n) :
    fderiv ℝ f x v p=fderiv ℝ (fun z=>f z p) x v := by
  let P := EuclideanSpace.proj (𝕜:=ℝ) p
  change _=fderiv ℝ (P ∘ f) x v
  rw [fderiv_comp x P.differentiableAt hf,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
  rfl

lemma nativePackedTensor_smooth5 {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {t : E→Fin 5→(Fin n→Fin 5)→ℝ}
    (ht : ∀ k i,ContDiffOn ℝ ∞ (fun z=>t z k i) U) :
    ContDiffOn ℝ ∞ (fun z=>packNativeTensor5 (t z)) U := by
  refine contDiffOn_piLp' 2 fun p=>?_
  exact ht p.1 p.2

lemma nativeReferenceSlice_fderiv5 {f : Vec5→ℝ} {X : Vec4}
    (hf : DifferentiableAt ℝ f (embed4_5 0 X)) (v : Vec4) :
    fderiv ℝ (fun z=>f (embed4_5 0 z)) X v=
      ∑ j : Fin 4,v j*pderiv5 j.succ f (embed4_5 0 X) := by
  have he : (fun z=>f (embed4_5 0 z))=f ∘ (embed04CLM : Vec4→Vec5) := funext fun z=>by simp [embed04CLM_apply]
  have hf' : DifferentiableAt ℝ f (embed04CLM X) := by rw [embed04CLM_apply]; exact hf
  rw [he,fderiv_comp X hf' embed04CLM.differentiableAt,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
  have h : embed04CLM v=∑ j : Fin 4,v j • basisVec5 j.succ := by
    ext i; fin_cases i <;> simp [embed04CLM_apply,embed4_5,mkVec5,Fin.sum_univ_four,basisVec5,EuclideanSpace.single]
  rw [h,map_sum]
  simp only [map_smul,smul_eq_mul,pderiv5,Coordinate.partialAlong,embed04CLM_apply]

/-- Actual time-zero derivative reduction of the boosted mixed
tensor. The spatial reference directions and the singular
spin endomorphism both come from the same true stationary
coordinate gradient, with no scalar time-independence premise. -/
theorem nativeReferenceBundleDirectional_eq5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5)
    (hTi : ∀ s : ℝ,∀ x∈S.collarDomain5,T (x+s • basisVec5 0)=T x)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) (a : Fin 5) (k : Fin 5) (i : Fin n→Fin 5) :
    let t:=fun z=>frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z)
    let u:=fun z=>packNativeTensor5 (t (embed4_5 0 z))
    let Q:=nativeReferenceDerivativeMatrix5 S g Ω₁ Ω₂ X
    nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ a) (nativeReferenceSpin4 S g Ω₁ Ω₂ a)
      u X (k,i)=∑ j : Fin 5,Q j a*pderiv5 j (fun z=>t z k i) (embed4_5 0 X) := by
  intro t u Q
  let x:=embed4_5 0 X
  have hX : x∈nativeNonzeroCalibratedDomain5 S g := by
    refine ⟨embedSection_maps S hx.1,?_⟩
    unfold calR5 calR4
    rw [proj4_embed4_5]
    exact div_ne_zero hx.2 (collingFactor4_pos S g X).ne'
  have ht : ∀ k i,ContDiffOn ℝ ∞ (fun z=>t z k i) (nativeNonzeroCalibratedDomain5 S g) :=
    frameTensor_smooth5 (nativeStationaryBoost_smooth5 D) (fun z hz=>nativeStationaryBoost_det_ne5 D hz)
      (fun k i=>(hT k i).mono fun _ hz=>hz.1)
  have hm : MapsTo (embed4_5 0) (nativeSignedShell4 S) (nativeNonzeroCalibratedDomain5 S g) := by
    intro z hz
    refine ⟨embedSection_maps S hz.1,?_⟩
    unfold calR5 calR4
    rw [proj4_embed4_5]
    exact div_ne_zero hz.2 (collingFactor4_pos S g z).ne'
  have hu : ContDiffOn ℝ ∞ u (nativeSignedShell4 S) :=
    (nativePackedTensor_smooth5 ht).comp embedSection_smooth.contDiffOn hm
  have hu' := ((hu.contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp))
  have ht' := (((ht k i).contDiffAt ((nativeNonzeroCalibratedDomain_open5 D).mem_nhds hX)).differentiableAt (by simp))
  have htime := nativeStationaryBoostedTensor_timeDerivative5 D hT hTi hX k i
  unfold nativeBundleDirectional4
  simp only [PiLp.add_apply,nativeTensorFibre_fderiv_apply5 hu',nativeReferenceSpin4,
    _root_.smul_apply,PiLp.smul_apply,smul_eq_mul,nativeTensorSlotCLM_apply5]
  change fderiv ℝ (fun z=>t (embed4_5 0 z) k i) X (nativeReferenceBase4 S g Ω₁ Ω₂ a X)+
    Q 0 a*frameSlotAction5 (nativeRotationGenerator5 Ω₁ Ω₂) (t x) k i=_
  change pderiv5 0 (fun z=>t z k i) x=frameSlotAction5 (nativeRotationGenerator5 Ω₁ Ω₂) (t x) k i at htime
  rw [nativeReferenceSlice_fderiv5 ht',←htime,Fin.sum_univ_succ (f:=fun j : Fin 5=>Q j a*pderiv5 j (fun z=>t z k i) (embed4_5 0 X))]
  simp_rw [nativeReferenceBase_succ_entry4]
  change (∑ j : Fin 4,Q j.succ a*pderiv5 j.succ (fun z=>t z k i) x)+_= _
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

