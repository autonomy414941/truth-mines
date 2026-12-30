/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceWaveFlux5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

def nativeReferenceSliceFlux5 {n : ℕ} (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (H : Sym2Field5) (u : Vec4→NativeTensorFibre5 n) (i : Fin 5) (X : Vec4) : NativeTensorFibre5 n :=
  ∑ j : Fin 5,H (embed4_5 0 X) i j • nativeBundleDirectional4 (nativeReferenceBase4 S g a b j)
    (nativeReferenceSpin4 S g a b j) u X

lemma nativeReferenceSliceFlux_smooth5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {u : Vec4→NativeTensorFibre5 n} (hu : ContDiffOn ℝ ∞ u (nativeSignedShell4 S)) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativeReferenceSliceFlux5 S g Ω₁ Ω₂ H u i) (nativeSignedShell4 S) :=
  ContDiffOn.sum fun j _=>((hH i j).comp embedSection_smooth.contDiffOn
    (fun _ hz=>embedSection_maps S hz.1)).smul
    (nativeBundleDirectional_smooth4 (nativeSignedShell_open4 S) (nativeReferenceBase_smooth4 D j)
      (nativeReferenceSpin_smooth4 D j) hu)

lemma nativeStationaryBoostedTensor_smooth5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5) :
    ContDiffOn ℝ ∞ (fun z=>packNativeTensor5 (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z)))
      (nativeNonzeroCalibratedDomain5 S g) :=
  nativePackedTensor_smooth5 (frameTensor_smooth5 (nativeStationaryBoost_smooth5 D)
    (fun _ hz=>nativeStationaryBoost_det_ne5 D hz) (fun k i=>(hT k i).mono fun _ hz=>hz.1))

lemma nativeSignedShell_embed_nonzero5 (S : CompactT2HorizonShell3) (g : Sym2Field5) :
    MapsTo (embed4_5 0) (nativeSignedShell4 S) (nativeNonzeroCalibratedDomain5 S g) := by
  intro z hz
  refine ⟨embedSection_maps S hz.1,?_⟩
  unfold calR5 calR4
  rw [proj4_embed4_5]
  exact div_ne_zero hz.2 (collingFactor4_pos S g z).ne'

/-- The coordinate flux is the true reference flux multiplied by
the actual density and the exact reference-to-coordinate derivative
matrix. No formal invariance of a singular coordinate divergence is
assumed; this is a pointwise matrix identity for the actual data. -/
theorem nativeStationaryReferenceFlux_factor5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (hC : collingPosConst5 S g≠0)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5)
    (hTi : ∀ s : ℝ,∀ x∈S.collarDomain5,T (x+s • basisVec5 0)=T x)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) (i : Fin 5) :
    let t:=fun z=>packNativeTensor5 (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z))
    let u:=fun z=>t (embed4_5 0 z)
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    let F:=nativeReferenceSliceFlux5 S g Ω₁ Ω₂ H u
    let Q:=nativeReferenceDerivativeMatrix5 S g Ω₁ Ω₂ X
    nativePackedScalarFlux5 (stationaryChartMetric5 Ω₁ Ω₂ g) t i (embed4_5 0 X)=
      (collingPosConst5 S g*nativePhysicalWaveDensity4 S g X) • ∑ j : Fin 5,Q i j • F j X := by
  intro t u H F Q
  let x:=embed4_5 0 X
  let G:=stationaryChartMetric5 Ω₁ Ω₂ g
  let Γ:=collingFactor4 S g X
  let C:=collingPosConst5 S g
  let μ:=nativeMetricDensity5 G x
  have hx' : x∈nativeNonzeroCalibratedDomain5 S g := nativeSignedShell_embed_nonzero5 S g hx
  have ht := nativeStationaryBoostedTensor_smooth5 D hT
  have hd := ((ht.contDiffAt ((nativeNonzeroCalibratedDomain_open5 D).mem_nhds hx')).differentiableAt (by simp))
  have hmat := nativeReferencePrincipal_matrix_transfer5 D hA hB hx' (embed4_5_zero _ _)
  dsimp only at hmat
  rw [show proj4 x=X from proj4_embed4_5 _ _] at hmat
  change Q*H x*Q.transpose=(collingFactor5 S g x/C) • (G x)⁻¹ at hmat
  have hΓ : collingFactor5 S g x=Γ := by unfold collingFactor5 Γ x; rw [proj4_embed4_5]
  rw [hΓ] at hmat
  have hμ : nativePhysicalWaveDensity4 S g X=μ/Γ:=nativePhysicalWaveDensity_identity4 Ω₁ Ω₂ hx
  have hΓ' := (collingFactor4_pos S g X).ne'
  ext p
  let dvec : Fin 5→ℝ := fun j=>pderiv5 j (fun z=>t z p) x
  have hF (a : Fin 5) : F a X p=(H x *ᵥ (Q.transpose *ᵥ dvec)) a := by
    unfold F nativeReferenceSliceFlux5
    simp only [nativeFibre_sum_apply5,PiLp.smul_apply,smul_eq_mul]
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun j _=>?_
    have he := nativeReferenceBundleDirectional_eq5 D hT hTi hx j p.1 p.2
    change nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ j) (nativeReferenceSpin4 S g Ω₁ Ω₂ j) u X p=
      ∑ l : Fin 5,Q l j*dvec l at he
    rw [he]
    rfl
  have hG : nativePackedScalarFlux5 G t i x p=μ*((G x)⁻¹ *ᵥ dvec) i := by
    rw [nativePackedScalarFlux_apply5 G hd i p]
    rfl
  have he : Q *ᵥ (H x *ᵥ (Q.transpose *ᵥ dvec))=(Γ/C) • ((G x)⁻¹ *ᵥ dvec) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hmat,Matrix.smul_mulVec]
  have hi:=congrFun he i
  change nativePackedScalarFlux5 G t i x p=(C*nativePhysicalWaveDensity4 S g X)*
    ((∑ j : Fin 5,Q i j • F j X) : NativeTensorFibre5 n) p
  simp only [nativeFibre_sum_apply5,PiLp.smul_apply,smul_eq_mul,hF]
  change nativePackedScalarFlux5 G t i x p=(C*nativePhysicalWaveDensity4 S g X)*(Q *ᵥ (H x *ᵥ (Q.transpose *ᵥ dvec))) i
  rw [hG,hμ,hi]
  change _=C*(μ/Γ)*(Γ/C*((G x)⁻¹ *ᵥ dvec) i)
  have hC' : C≠0:=hC
  have hΓ'' : Γ≠0:=hΓ'
  field_simp [hC',hΓ'']

lemma nativeTensorSlice_partial5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec5→E} {X : Vec4} (hf : DifferentiableAt ℝ f (embed4_5 0 X)) (j : Fin 4) :
    fderiv ℝ (fun z=>f (embed4_5 0 z)) X (basisVec4 j)=
      nativeTensorPartial5 f j.succ (embed4_5 0 X) := by
  have he : (fun z=>f (embed4_5 0 z))=f ∘ (embed04CLM : Vec4→Vec5) := funext fun z=>by simp [embed04CLM_apply]
  have hf' : DifferentiableAt ℝ f (embed04CLM X) := by rw [embed04CLM_apply]; exact hf
  rw [he,fderiv_comp X hf' embed04CLM.differentiableAt,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
  have hb : embed04CLM (basisVec4 j)=basisVec5 j.succ := by
    ext i; fin_cases i <;> fin_cases j <;> simp [embed04CLM_apply,embed4_5,mkVec5,basisVec4,basisVec5,EuclideanSpace.single]
  rw [hb,embed04CLM_apply]
  rfl

/-- Exact physical stationary wave reduction. The singular time
derivative is a skew zeroth-order action in every tensor component;
the remaining flux differentiations are genuine ambient spatial
divergences. The normalized density is still physical here. -/
theorem nativeStationaryReferenceWave_eq5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (hC : collingPosConst5 S g≠0)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5)
    (hTi : ∀ s : ℝ,∀ x∈S.collarDomain5,T (x+s • basisVec5 0)=T x)
    {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    let G:=stationaryChartMetric5 Ω₁ Ω₂ g
    let t:=fun z=>packNativeTensor5 (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z))
    let u:=fun z=>t (embed4_5 0 z)
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    let F:=nativeReferenceSliceFlux5 S g Ω₁ Ω₂ H u
    (collingFactor4 S g X/collingPosConst5 S g) • nativePackedScalarWave5 G t (embed4_5 0 X)=
      nativeBundleDivergence4 (nativePhysicalWaveDensity4 S g)
        (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeReferenceSpin4 S g Ω₁ Ω₂) F X := by
  intro G t u H F
  let μ:=nativePhysicalWaveDensity4 S g
  let C:=collingPosConst5 S g
  let Q:=fun z=>nativeReferenceDerivativeMatrix5 S g Ω₁ Ω₂ z
  let V:=nativeReferenceBase4 S g Ω₁ Ω₂
  let J:=nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂
  let K:=nativeTensorSlotCLM5 (n:=n) (nativeRotationGenerator5 Ω₁ Ω₂)
  let x:=embed4_5 0 X
  let U:=nativeNonzeroCalibratedDomain5 S g
  let U4:=nativeSignedShell4 S
  have hx':x∈U:=nativeSignedShell_embed_nonzero5 S g hx
  have ht:=nativeStationaryBoostedTensor_smooth5 D hT
  have hu : ContDiffOn ℝ ∞ u U4 := ht.comp embedSection_smooth.contDiffOn (nativeSignedShell_embed_nonzero5 S g)
  have hH := nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hF (i : Fin 5) := nativeReferenceSliceFlux_smooth5 D hH hu i
  have hμ := nativePhysicalWaveDensity_smooth4 D
  have hV := nativeReferenceBase_smooth4 D
  have hu4:= (nativeSignedShell_open4 S).mem_nhds hx
  have hvac:=stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂
  have hg(i j : Fin 5) : ContDiffOn ℝ ∞ (fun z=>G z i j) U := (hvac.smooth i j).mono fun _ hz=>hz.1
  have hd(z : Vec5) (hz : z∈U) : (G z).det≠0 := (hvac.lorentzian z hz.1).det_neg.ne
  have hs(z : Vec5) (hz : z∈U) : (G z).IsSymm := (hvac.lorentzian z hz.1).isSymm
  have hw := nativePackedScalarWave_divergence5 (nativeNonzeroCalibratedDomain_open5 D) hg hs hd ht hx'
  rw [Fin.sum_univ_succ] at hw
  have hFtime := nativePackedScalarFlux_timeDerivative5 D ht K
    (fun z hz=>nativeStationaryBoostedTensor_packedTime5 D hT hTi hz) hx' 0
  have hFactor (i : Fin 5) (z : Vec4) (hz : z∈U4) :
      nativePackedScalarFlux5 G t i (embed4_5 0 z)=(C*μ z) • ∑ j : Fin 5,Q z i j • F j z :=
    nativeStationaryReferenceFlux_factor5 D hA hB hC hT hTi hz i
  have hTime : nativeTensorPartial5 (nativePackedScalarFlux5 G t 0) 0 x=
      (C*μ X) • ∑ a : Fin 5,J a X (F a X) := by
    rw [hFtime,hFactor 0 X hx,map_smul,map_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _=>by
      unfold J nativeReferenceSpin4 K
      rw [map_smul,_root_.smul_apply]
  have hSpatial (i : Fin 4) : nativeTensorPartial5 (nativePackedScalarFlux5 G t i.succ) i.succ x=
      C • ∑ a : Fin 5,fderiv ℝ (fun z=>(μ z*V a z i) • F a z) X (basisVec4 i) := by
    have hf := (((nativePackedScalarFlux_smooth5 (nativeNonzeroCalibratedDomain_open5 D) hg hd ht i.succ).contDiffAt
      ((nativeNonzeroCalibratedDomain_open5 D).mem_nhds hx')).differentiableAt (by simp))
    rw [←nativeTensorSlice_partial5 hf i]
    have hev : (fun z=>nativePackedScalarFlux5 G t i.succ (embed4_5 0 z))=ᶠ[𝓝 X]
        fun z=>C • ∑ a : Fin 5,(μ z*V a z i) • F a z := by
      filter_upwards [hu4] with z hz
      rw [hFactor i.succ z hz,mul_smul,Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _=>?_
      rw [smul_smul]
      change (μ z*Q z i.succ a) • F a z=_
      have he : (V a z) i=Q z i.succ a:=nativeReferenceBase_succ_entry4 S g Ω₁ Ω₂ a z i
      rw [he]
    rw [hev.fderiv_eq]
    have hf' (a : Fin 5) : DifferentiableAt ℝ (fun z=>(μ z*V a z i) • F a z) X := by
      have h₁ := (hμ.contDiffAt hu4).differentiableAt (by simp)
      have h₂ := ((hV a).contDiffAt hu4).differentiableAt (by simp)
      have h₃ := ((hF a).contDiffAt hu4).differentiableAt (by simp)
      exact (h₁.mul ((proj4CLM i).differentiableAt.comp X h₂)).smul h₃
    rw [fderiv_fun_smul (differentiableAt_const C) (DifferentiableAt.fun_sum fun a _=>hf' a)]
    rw [(hasFDerivAt_const C X).fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
      _root_.zero_apply,zero_smul,add_zero]
    rw [fderiv_fun_sum (fun a _=>hf' a),_root_.sum_apply]
  change nativeMetricDensity5 G x • nativePackedScalarWave5 G t x=
    nativeTensorPartial5 (nativePackedScalarFlux5 G t 0) 0 x+
      ∑ i : Fin 4,nativeTensorPartial5 (nativePackedScalarFlux5 G t i.succ) i.succ x at hw
  rw [hTime] at hw
  simp only [hSpatial,←Finset.smul_sum] at hw
  have hswap :
      (∑ i : Fin 4,∑ a : Fin 5,fderiv ℝ (fun z=>(μ z*V a z i) • F a z) X (basisVec4 i))=
      ∑ a : Fin 5,∑ i : Fin 4,fderiv ℝ (fun z=>(μ z*V a z i) • F a z) X (basisVec4 i) :=
    Finset.sum_comm
  rw [hswap] at hw
  have hμd := (hμ.contDiffAt hu4).differentiableAt (by simp)
  have hVd (a : Fin 5) := ((hV a).contDiffAt hu4).differentiableAt (by simp)
  have hFd (a : Fin 5) := ((hF a).contDiffAt hu4).differentiableAt (by simp)
  have hprod :
      (∑ a : Fin 5,∑ i : Fin 4,fderiv ℝ (fun z=>(μ z*V a z i) • F a z) X (basisVec4 i))=
      ∑ a : Fin 5,(μ X • fderiv ℝ (F a) X (V a X)+nativeDivergence4 (fun z=>μ z • V a z) X • F a X) :=
    Finset.sum_congr rfl fun a _=>nativeSpatialFlux_product4 hμd (hVd a) (hFd a)
  rw [hprod] at hw
  have hμEq : μ X=nativeMetricDensity5 G x/collingFactor4 S g X := nativePhysicalWaveDensity_identity4 Ω₁ Ω₂ hx
  have hμpos : 0<nativeMetricDensity5 G x := nativeMetricDensity_pos5 (hd x hx')
  have hμne : μ X≠0 := by rw [hμEq]; exact div_ne_zero hμpos.ne' (collingFactor4_pos S g X).ne'
  have hEq : (C*μ X) • nativeBundleDivergence4 μ V J F X=
      (C*μ X) • ∑ a : Fin 5,J a X (F a X)+
      C • ∑ a : Fin 5,(μ X • fderiv ℝ (F a) X (V a X)+nativeDivergence4 (fun z=>μ z • V a z) X • F a X) := by
    unfold nativeBundleDivergence4 nativeBundleDirectional4 nativeWeightedVectorDivergence4
    simp only [Finset.smul_sum,smul_add,smul_smul,Finset.sum_add_distrib]
    have hc (a : Fin 5) : C*μ X*(nativeDivergence4 (fun z=>μ z • V a z) X/μ X)=C*nativeDivergence4 (fun z=>μ z • V a z) X := by
      field_simp [hμne]
    simp_rw [hc]
    abel
  rw [←hEq] at hw
  have hw' := congrArg (fun v : NativeTensorFibre5 n=>(C*μ X)⁻¹ • v) hw
  simp only [smul_smul] at hw'
  have he : (C*μ X)⁻¹*(C*μ X)=1 := inv_mul_cancel₀ (mul_ne_zero hC hμne)
  rw [he,one_smul,hμEq] at hw'
  have he' : (C*(nativeMetricDensity5 G x/collingFactor4 S g X))⁻¹*nativeMetricDensity5 G x=
      collingFactor4 S g X/C := by
    field_simp [hC,hμpos.ne',(collingFactor4_pos S g X).ne']
  rw [he'] at hw'
  exact hw'

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

