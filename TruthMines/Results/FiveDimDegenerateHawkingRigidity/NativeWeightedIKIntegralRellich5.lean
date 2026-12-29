/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeWeightedIKIntegralSources5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeWeightedIKIntegralAlgebra5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKCapArith5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma nativeEnergyIntegrable_indicator4 {f : Vec4→ℝ} (hf : NativeEnergyIntegrable4 S f)
    {K : Set Vec4} (hK : MeasurableSet K) : NativeEnergyIntegrable4 S (K.indicator f) := by
  have he : (fun X=>nativeLogDensity4 S X*K.indicator f X)=K.indicator (fun X=>nativeLogDensity4 S X*f X) := by
    funext X
    by_cases hx:X∈K <;> simp [hx]
  change Integrable (fun X : Vec4=>nativeLogDensity4 S X*K.indicator f X)
  rw [he]
  exact hf.indicator hK

lemma nativeEnergyIntegral_indicator_eq_set4 {f : Vec4→ℝ} {K : Set Vec4} (hK : MeasurableSet K) :
    nativeEnergyIntegral4 S (K.indicator f)=∫ X in K,f X*nativeLogDensity4 S X := by
  unfold nativeEnergyIntegral4
  rw [←integral_indicator hK]
  congr 1
  funext X
  by_cases hx:X∈K
  · simp [hx,mul_comm]
  · simp [hx]

lemma nativeEnergyIntegral_split4 {f : Vec4→ℝ} (hf : NativeEnergyIntegrable4 S f)
    {K : Set Vec4} (hK : MeasurableSet K) :
    nativeEnergyIntegral4 S (K.indicator f)+nativeEnergyIntegral4 S (Kᶜ.indicator f)=nativeEnergyIntegral4 S f := by
  rw [←nativeEnergyIntegral_add4 (nativeEnergyIntegrable_indicator4 hf hK) (nativeEnergyIntegrable_indicator4 hf hK.compl)]
  congr 1
  funext X
  by_cases hx:X∈K <;> simp [hx]

lemma nativeEnergyIntegral_signed_eq_set4 {f : Vec4→ℝ} (h : ∀ X∉nativeSignedShell4 S,f X=0) :
    nativeEnergyIntegral4 S f=∫ X in nativeSignedShell4 S,f X*nativeLogDensity4 S X := by
  rw [←nativeEnergyIntegral_indicator_eq_set4 (nativeSignedShell_open4 S).measurableSet]
  congr 1
  funext X
  by_cases hx:X∈nativeSignedShell4 S
  · simp [hx]
  · simp [hx,h X hx]

/-- Integrate the true pointwise coercivity and exact signed Rellich
flux identity, and estimate the signed pairing by the large rate.
The cap and off-cap masses are complementary parts of the same
positive energy. -/
theorem nativeWeightedIK_rellich_integral4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (b δ η τ t₀ a : ℝ) (N : ℕ) {c ε L : ℝ}
    (hb : 0≤b) (hb' : b≤1) (hL : 1≤L) (_hτ : 0<τ)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→X∈compactNativeShell S)
    (hi : NativeWeightedIKIntegrability5 P (nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)) b δ η τ t₀ a N)
    (hRate : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),L≤nativeCappedRate4 S g δ η τ X)
    (hPoint : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),
      let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
      let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
      let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v X
      let Q:=nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) v X
      let J:=nativeWeightedMultiplierEnergy4 S g Ω₁ Ω₂ H (nativeCappedRate4 S g δ η τ) v X
      c*(E+(if |calR4 S g X|≤Real.exp 1*η/τ^2 then 0 else Q))+J-
        2*(if |calR4 S g X|≤Real.exp 1*η/τ^2 then Q else 0)-ε*Q≤
        nativeCappedReferenceInterior4 S g Ω₁ Ω₂ H b δ η τ v X) :
    let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
    let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
    let E:=nativeEnergyIntegral4 S (nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v)
    let Q:=nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) v
    let cap:=nativeBundleCapRegion5 S g (Real.exp 1*η/τ^2)
    let Qc:=nativeEnergyIntegral4 S (cap.indicator Q)
    let Qo:=nativeEnergyIntegral4 S (capᶜ.indicator Q)
    let J:=nativeEnergyIntegral4 S (nativeWeightedMultiplierEnergy4 S g Ω₁ Ω₂ H (nativeCappedRate4 S g δ η τ) v)
    let Pnorm:=nativeEnergyIntegral4 S (fun X=>‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2)
    let Pair:=nativeEnergyIntegral4 S (nativeWeightedPairing4 S g Ω₁ Ω₂ H b δ η τ v)
    0≤Qc ∧ 0≤Qo ∧ Qc+Qo=nativeEnergyIntegral4 S Q ∧
      c*(E+Qo)+J≤Pair+2*Qc+ε*(Qc+Qo) ∧ Pair≤J/2+(Pnorm+Qc+Qo)/L := by
  intro H v EI Q cap QcI QoI JI PI PairI
  let K:=nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v
  let l:=nativeCappedRate4 S g δ η τ
  let J:=nativeWeightedMultiplierEnergy4 S g Ω₁ Ω₂ H l v
  let Pnorm:=fun X=>‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2
  let Pair:=nativeWeightedPairing4 S g Ω₁ Ω₂ H b δ η τ v
  let Interior:=nativeCappedReferenceInterior4 S g Ω₁ Ω₂ H b δ η τ v
  let Qc:=cap.indicator Q
  let Qo:=capᶜ.indicator Q
  let w:=nativeReferenceMultiplierDeriv4 S g Ω₁ Ω₂ H v
  have hK:=nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)
  have hKS:=nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1)
  have hv:=nativePreparedWeightedW_smoothOn4 D P δ η τ t₀ a N
  have hvS:tsupport v⊆K:=nativePreparedWeightedSection_tsupport4 D δ η τ t₀ a N (nativePreparedWFrame4 P) hsmall
  have hcapM : MeasurableSet cap:=preparedCap_measurable5 D (Real.exp 1*η/τ^2)
  have hQci:=nativeEnergyIntegrable_indicator4 hi.mass hcapM
  have hQoi:=nativeEnergyIntegrable_indicator4 hi.mass hcapM.compl
  have hQnon (X : Vec4):0≤Q X:=by unfold Q nativeWeightedMass4; positivity
  have hQcN (X : Vec4):0≤Qc X:=by by_cases hx:X∈cap <;> simp [Qc,hx,hQnon]
  have hQoN (X : Vec4):0≤Qo X:=by by_cases hx:X∈cap <;> simp [Qo,hx,hQnon]
  have hQsplit: QcI+QoI=nativeEnergyIntegral4 S Q:=nativeEnergyIntegral_split4 hi.mass hcapM
  have hQsum (X : Vec4): Qc X+Qo X=Q X:=by by_cases hx:X∈cap <;> simp [Qc,Qo,hx]
  have hv0 {X : Vec4} (hx : X∉K):v X=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hvS h))
  have hw0 {X : Vec4} (hx : X∉K):w X=0:=nativeBundleDirectional_zero_off4 _ _ (fun h=>hx (hvS h))
  have hz0 (i : Fin 5) {X : Vec4} (hx : X∉K):
      nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i) (nativeReferenceSpin4 S g Ω₁ Ω₂ i) v X=0:=
    nativeBundleDirectional_zero_off4 _ _ (fun h=>hx (hvS h))
  have hE0 {X : Vec4} (hx : X∉K):E X=0:=by unfold E nativeWeightedJetEnergy4; simp [hz0 _ hx]
  have hQ0 {X : Vec4} (hx : X∉K):Q X=0:=by unfold Q nativeWeightedMass4; simp [hv0 hx]
  have hQc0 {X : Vec4} (hx : X∉K):Qc X=0:=by by_cases h:X∈cap <;> simp [Qc,h,hQ0 hx]
  have hQo0 {X : Vec4} (hx : X∉K):Qo X=0:=by by_cases h:X∈cap <;> simp [Qo,h,hQ0 hx]
  have hJ0 {X : Vec4} (hx : X∉K):J X=0:=by unfold J nativeWeightedMultiplierEnergy4; change l X*‖w X‖^2=0; simp [hw0 hx]
  have hP0 {X : Vec4} (hx : X∉K):Pnorm X=0:=by unfold Pnorm; simp [nativeCappedReferenceOperator_zero_off4 H δ η τ (fun h=>hx (hvS h))]
  have hPair0 {X : Vec4} (hx : X∉K):Pair X=0:=by unfold Pair nativeWeightedPairing4; simp [hv0 hx,show nativeReferenceMultiplierDeriv4 S g Ω₁ Ω₂ H v X=0 from hw0 hx]
  have hInterior0 {X : Vec4} (hx : X∉K):Interior X=0:=by
    unfold Interior nativeCappedReferenceInterior4
    dsimp only
    have hz (i : Fin 5):nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i)
      (nativeReferenceSpin4 (n:=3) S g Ω₁ Ω₂ i) v X=0:=hz0 i hx
    have hF (i : Fin 5):nativeBundleMetricFlux4 (fun X i j=>H (embed4_5 0 X) i j)
        (fun i=>nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i) (nativeReferenceSpin4 (n:=3) S g Ω₁ Ω₂ i) v) i X=0:=by
      unfold nativeBundleMetricFlux4; simp [hz]
    simp [nativeBundleRellichInterior4,hv0 hx,hz,hF,show nativeBundleDirectional4
      (nativeBundleMultiplierBase4 (nativeReferenceBase4 S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H))
      (nativeBundleMultiplierSpin4 (nativeReferenceSpin4 (n:=3) S g Ω₁ Ω₂) (nativeMultiplierCoefficient4 S H)) v X=0 from hw0 hx]
  obtain ⟨hInt,hIdentity⟩:=nativeCappedReferenceRellich_integrated4 D hAs hBs hA hB b δ η τ hv
    (hK.of_isClosed_subset (isClosed_tsupport _) hvS) (hvS.trans hKS)
  have hInteriorInt:NativeEnergyIntegrable4 S Interior:=hInt
  have hEqInt:PairI=nativeEnergyIntegral4 S Interior:=hIdentity
  let LHS:=fun X=>c*(E X+Qo X)+J X
  let RHS:=fun X=>Interior X+2*Qc X+ε*(Qc X+Qo X)
  have hLHS : NativeEnergyIntegrable4 S LHS:=nativeEnergyIntegrable_add4
    (nativeEnergyIntegrable_const_mul4 (nativeEnergyIntegrable_add4 hi.jet hQoi) c) hi.multiplier
  have hRHS : NativeEnergyIntegrable4 S RHS:=nativeEnergyIntegrable_add4
    (nativeEnergyIntegrable_add4 hInteriorInt (nativeEnergyIntegrable_const_mul4 hQci 2))
    (nativeEnergyIntegrable_const_mul4 (nativeEnergyIntegrable_add4 hQci hQoi) ε)
  have hlow (X : Vec4):LHS X≤RHS X:=by
    by_cases hx:X∈K
    · have hs:=hKS hx
      have h:=hPoint X hx
      by_cases hc:|calR4 S g X|≤Real.exp 1*η/τ^2
      · have hmem:X∈cap:=⟨hs,hc⟩
        change c*(E X+(if |calR4 S g X|≤Real.exp 1*η/τ^2 then 0 else Q X))+J X-
          2*(if |calR4 S g X|≤Real.exp 1*η/τ^2 then Q X else 0)-ε*Q X≤Interior X at h
        simp only [hc,ite_true] at h
        unfold LHS RHS Qc Qo
        simp only [Set.indicator_of_mem hmem,Set.indicator_of_notMem (show X∉capᶜ from by simpa using hmem)]
        linarith only [h]
      · have hmem:X∉cap:=fun hm=>hc hm.2
        change c*(E X+(if |calR4 S g X|≤Real.exp 1*η/τ^2 then 0 else Q X))+J X-
          2*(if |calR4 S g X|≤Real.exp 1*η/τ^2 then Q X else 0)-ε*Q X≤Interior X at h
        simp only [hc,ite_false] at h
        unfold LHS RHS Qc Qo
        simp only [Set.indicator_of_notMem hmem,Set.indicator_of_mem (show X∈capᶜ from hmem)]
        linarith only [h]
    · simp [LHS,RHS,hE0 hx,hQo0 hx,hQc0 hx,hJ0 hx,hInterior0 hx]
  have hLInt:=nativeEnergyIntegral_mono4 hLHS hRHS hlow
  unfold LHS RHS at hLInt
  rw [nativeEnergyIntegral_add4 (nativeEnergyIntegrable_const_mul4 (nativeEnergyIntegrable_add4 hi.jet hQoi) c) hi.multiplier,
    nativeEnergyIntegral_const_mul4,nativeEnergyIntegral_add4 hi.jet hQoi,
    nativeEnergyIntegral_add4 (nativeEnergyIntegrable_add4 hInteriorInt (nativeEnergyIntegrable_const_mul4 hQci 2))
      (nativeEnergyIntegrable_const_mul4 (nativeEnergyIntegrable_add4 hQci hQoi) ε),
    nativeEnergyIntegral_add4 hInteriorInt (nativeEnergyIntegrable_const_mul4 hQci 2),nativeEnergyIntegral_const_mul4,
    nativeEnergyIntegral_const_mul4,nativeEnergyIntegral_add4 hQci hQoi,←hEqInt] at hLInt
  refine ⟨nativeEnergyIntegral_nonneg4 hQcN,nativeEnergyIntegral_nonneg4 hQoN,hQsplit,hLInt,?_⟩
  let PairRHS:=fun X=>(1/2:ℝ)*J X+(1/L)*(Pnorm X+Q X)
  have hPairRHS:NativeEnergyIntegrable4 S PairRHS:=nativeEnergyIntegrable_add4
    (nativeEnergyIntegrable_const_mul4 hi.multiplier (1/2)) (nativeEnergyIntegrable_const_mul4 (nativeEnergyIntegrable_add4 hi.psrc hi.mass) (1/L))
  have hPair (X : Vec4):Pair X≤PairRHS X:=by
    by_cases hx:X∈K
    · have hb:=nativeRellich_pairing_bound5 (nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X) (w X) (v X)
        hb hb' (by linarith : 0<L) (hRate X hx)
      change Pair X≤J X/2+(Pnorm X+Q X)/L at hb
      exact hb.trans_eq (by unfold PairRHS; ring)
    · simp [PairRHS,hPair0 hx,hJ0 hx,hP0 hx,hQ0 hx]
  have hPI:=nativeEnergyIntegral_mono4 hi.pairing hPairRHS hPair
  unfold PairRHS at hPI
  rw [nativeEnergyIntegral_add4 (nativeEnergyIntegrable_const_mul4 hi.multiplier (1/2))
    (nativeEnergyIntegrable_const_mul4 (nativeEnergyIntegrable_add4 hi.psrc hi.mass) (1/L)),
    nativeEnergyIntegral_const_mul4,nativeEnergyIntegral_const_mul4,nativeEnergyIntegral_add4 hi.psrc hi.mass,←hQsplit] at hPI
  exact hPI.trans_eq (by ring)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

