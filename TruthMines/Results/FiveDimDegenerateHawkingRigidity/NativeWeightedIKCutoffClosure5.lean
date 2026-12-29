/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeWeightedIKRemainderIntegral5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

/-- The final quantitative scalar absorption lemma's interface, used
only after every physical integral inequality has been derived. -/
abbrev NativeIKIntegralAbsorption5 (c Cmean Csrc ε L C : ℝ) : Prop :=
  ∀ {E J Qc Qo Y T B R P Pnorm : ℝ},
    0≤E→0≤J→0≤Qc→0≤Qo→0≤Y→0≤T→0≤B→0≤R→0≤Pnorm→
    c*(E+Qo)+J≤P+2*Qc+ε*(Qc+Qo)→
    Qc≤ε*(E+Qc+Qo)+Cmean*B→
    Pnorm≤Csrc*(E+Qc+Qo+Y+R)→
    T≤Csrc*(E+Qc+Qo+Y+R)→
    B≤Csrc*(Y+R)→
    L^2*Y≤T→
    P≤J/2+(Pnorm+Qc+Qo)/L→
    E+Qc+Qo+J+T≤C*R

/-- Put the derived genuine curvature wave, six-field transport,
cap and twice-transported deformation estimates into a single
finite-cutoff bound. No separated angular zero mode is discarded. -/
theorem nativeWeightedIK_cutoff_energy5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (b δ η τ t₀ a : ℝ) (N : ℕ) {c ε Cmean Csrc L Cabs : ℝ}
    (hb : 0≤b) (hb' : b≤1) (hL : 1≤L) (hτ : 0<τ) (hδ : 0≤δ) (hCsrc : 1≤Csrc)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→X∈compactNativeShell S)
    (hN : 1-(N:ℝ)≤a)
    (hRate : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),L≤nativeCappedRate4 S g δ η τ X)
    (hLow : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),
      let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
      let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
      let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v X
      let Q:=nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) v X
      let J:=nativeWeightedMultiplierEnergy4 S g Ω₁ Ω₂ H (nativeCappedRate4 S g δ η τ) v X
      c*(E+(if |calR4 S g X|≤Real.exp 1*η/τ^2 then 0 else Q))+J-
        2*(if |calR4 S g X|≤Real.exp 1*η/τ^2 then Q else 0)-ε*Q≤
        nativeCappedReferenceInterior4 S g Ω₁ Ω₂ H b δ η τ v X)
    (hSource : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),
      let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
      let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v X
      let Q:=nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) v X
      let Y:=nativeWeightedYEnergy4 P δ η τ t₀ a N X
      let R:=nativeWeightedRemainder4 P δ η τ t₀ a N X
      let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
      ‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2≤Csrc*(E+Q+Y+R) ∧
      nativeWeightedYSourceEnergy4 P δ η τ t₀ a N X≤Csrc*(E+Q+Y+R) ∧
      ‖nativeWeightedYSource4 P δ η τ t₀ a N .B X‖^2≤Csrc*(Y+R))
    (hCap :
      let v:=nativePreparedCapW4 P δ η τ t₀ a N
      let bv:=nativePreparedCapB4 P δ η τ t₀ a N
      let μ:=nativeLogDensity4 S
      (∫ X in nativeBundleCapRegion5 S g (Real.exp 1*η/τ^2),nativeCapMassSq5 S g δ η τ v X*μ X)≤
        ε*((∫ X in nativeSignedShell4 S,nativeCapJetSq5 S g Ω₁ Ω₂ v X*μ X)+
          (∫ X in nativeSignedShell4 S,nativeCapMassSq5 S g δ η τ v X*μ X))+
        Cmean*(∫ X in nativeSignedShell4 S,nativeCapMassSq5 S g δ η τ bv X*μ X))
    (hAbs : NativeIKIntegralAbsorption5 c Cmean Csrc ε L Cabs) :
    (∫ X in nativeLimitBand5 S g (-(N:ℝ)) (a+1),
      nativeLimitCutoffEnergy5 S g δ η τ t₀ a N (nativePreparedFieldEnergy4 P) X)≤
      Cabs*nativeEnergyIntegral4 S (nativeWeightedRemainderShell4 P δ η τ t₀ a N) := by
  let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
  let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
  let bv:=nativePreparedWeightedY4 P δ η τ t₀ a N .B
  let l:=nativeCappedRate4 S g δ η τ
  let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v
  let Q:=nativeWeightedMass4 l v
  let Y:=nativeWeightedYEnergy4 P δ η τ t₀ a N
  let R:=nativeWeightedRemainderShell4 P δ η τ t₀ a N
  let T:=nativeWeightedTransportMass4 P δ η τ t₀ a N
  let Bm:=nativeWeightedBMass4 P δ η τ t₀ a N
  let J:=nativeWeightedMultiplierEnergy4 S g Ω₁ Ω₂ H l v
  let Pnorm:=fun X=>‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2
  let Pair:=nativeWeightedPairing4 S g Ω₁ Ω₂ H b δ η τ v
  let cap:=nativeBundleCapRegion5 S g (Real.exp 1*η/τ^2)
  let EI:=nativeEnergyIntegral4 S E
  let JI:=nativeEnergyIntegral4 S J
  let Qc:=nativeEnergyIntegral4 S (cap.indicator Q)
  let Qo:=nativeEnergyIntegral4 S (capᶜ.indicator Q)
  let QI:=nativeEnergyIntegral4 S Q
  let YI:=nativeEnergyIntegral4 S Y
  let TI:=nativeEnergyIntegral4 S T
  let BI:=nativeEnergyIntegral4 S Bm
  let RI:=nativeEnergyIntegral4 S R
  let PI:=nativeEnergyIntegral4 S Pair
  let PNI:=nativeEnergyIntegral4 S Pnorm
  let K:=nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  have hH:=nativeReferencePrincipal_smooth5 (nativeNormalizedPrincipal_smooth5 D hAs hBs hA hB)
  have hi:=nativeWeightedIK_integrability5 D P hH b δ η τ t₀ a N hsmall hN
  obtain ⟨hPN,hT,hBsrc,hFloor⟩:=nativeWeightedIK_sources_integral4 D P H b δ η τ t₀ a N hδ hτ
    hCsrc hL hsmall hi hRate hSource
  obtain ⟨hQc,hQo,hQsplit,hRel,hPair⟩:=nativeWeightedIK_rellich_integral4 D P hAs hBs hA hB b δ η τ t₀ a N
    hb hb' hL hτ hsmall hi hRate hLow
  change Qc+Qo=QI at hQsplit
  change PNI≤Csrc*(EI+QI+YI+RI) at hPN
  change TI≤Csrc*(EI+QI+YI+RI) at hT
  change BI≤Csrc*(YI+RI) at hBsrc
  change L^2*YI≤TI at hFloor
  rw [←hQsplit] at hPN hT
  have hKS:=nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1)
  have hvS:tsupport v⊆K:=nativePreparedWeightedSection_tsupport4 D δ η τ t₀ a N (nativePreparedWFrame4 P) hsmall
  have hbS:tsupport bv⊆K:=nativePreparedWeightedSection_tsupport4 D δ η τ t₀ a N (nativePreparedYFrame4 P .B) hsmall
  have hv0 (X : Vec4) (hx : X∉K):v X=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hvS h))
  have hb0 (X : Vec4) (hx : X∉K):bv X=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hbS h))
  have hE0 (X : Vec4) (hx : X∉K):E X=0:=by
    unfold E nativeWeightedJetEnergy4
    exact Finset.sum_eq_zero fun i _=>by rw [nativeBundleDirectional_zero_off4 _ _ (fun h=>hx (hvS h)),norm_zero]; norm_num
  have hQ0 (X : Vec4) (hx : X∉K):Q X=0:=by unfold Q nativeWeightedMass4; simp [hv0 X hx]
  have hB0 (X : Vec4) (hx : X∉K):Bm X=0:=by unfold Bm nativeWeightedBMass4; change l X^2*‖bv X‖^2=0; simp [hb0 X hx]
  have hCap' : Qc≤ε*(EI+Qc+Qo)+Cmean*BI := by
    have hcapM:=preparedCap_measurable5 D (Real.exp 1*η/τ^2)
    have hEI:EI=∫ X in nativeSignedShell4 S,E X*nativeLogDensity4 S X:=
      nativeEnergyIntegral_signed_eq_set4 (fun X hx=>hE0 X (fun h=>hx (hKS h)))
    have hQI:QI=∫ X in nativeSignedShell4 S,Q X*nativeLogDensity4 S X:=
      nativeEnergyIntegral_signed_eq_set4 (fun X hx=>hQ0 X (fun h=>hx (hKS h)))
    have hBI:BI=∫ X in nativeSignedShell4 S,Bm X*nativeLogDensity4 S X:=
      nativeEnergyIntegral_signed_eq_set4 (fun X hx=>hB0 X (fun h=>hx (hKS h)))
    have hQcI:Qc=∫ X in cap,Q X*nativeLogDensity4 S X:=nativeEnergyIntegral_indicator_eq_set4 hcapM
    change (∫ X in cap,Q X*nativeLogDensity4 S X)≤ε*((∫ X in nativeSignedShell4 S,E X*nativeLogDensity4 S X)+
      (∫ X in nativeSignedShell4 S,Q X*nativeLogDensity4 S X))+Cmean*(∫ X in nativeSignedShell4 S,Bm X*nativeLogDensity4 S X) at hCap
    rw [←hQcI,←hEI,←hQI,←hBI,←hQsplit] at hCap
    exact hCap.trans_eq (by ring)
  have hE : 0≤EI:=nativeEnergyIntegral_nonneg4 fun X=>Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hJ : 0≤JI:=nativeEnergyIntegral_nonneg4 fun X=>mul_nonneg (cappedLambda5_pos hτ δ η _).le (sq_nonneg _)
  have hY : 0≤YI:=nativeEnergyIntegral_nonneg4 fun X=>by unfold Y nativeWeightedYEnergy4; positivity
  have hTnon : 0≤TI:=nativeEnergyIntegral_nonneg4 fun X=>by unfold T nativeWeightedTransportMass4 nativeWeightedYEnergy4; positivity
  have hBnon : 0≤BI:=nativeEnergyIntegral_nonneg4 fun X=>by unfold Bm nativeWeightedBMass4; positivity
  have hRnon : 0≤RI:=nativeEnergyIntegral_nonneg4 fun X=>by
    unfold R nativeWeightedRemainderShell4
    by_cases hx:X∈nativeSignedShell4 S
    · rw [Set.indicator_of_mem hx]
      unfold nativeWeightedRemainder4
      exact mul_nonneg (by positivity) (nativePreparedEnergy_nonneg4 P X)
    · simp [hx]
  have hPnon : 0≤PNI:=nativeEnergyIntegral_nonneg4 fun X=>sq_nonneg _
  have hPN' : PNI≤Csrc*(EI+Qc+Qo+YI+RI):=by simpa only [add_assoc] using hPN
  have hT' : TI≤Csrc*(EI+Qc+Qo+YI+RI):=by simpa only [add_assoc] using hT
  have hPair':PI≤JI/2+(PNI+Qc+Qo)/L:=hPair
  have hAbsI := hAbs hE hJ hQc hQo hY hTnon hBnon hRnon hPnon hRel hCap' hPN' hT' hBsrc hFloor hPair'
  let F:=fun X=>(nativePreparedWeight4 S g δ η τ t₀ a N X)^2*nativePreparedFieldEnergy4 P X
  have hF0 (X : Vec4) (hx : X∉K):F X=0:=by
    have he:nativeLimitCutoff4 S g a N X=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (nativeLimitCutoff4_support5 D a N hsmall h))
    simp [F,nativePreparedWeight4,he]
  have hField (X : Vec4):F X≤Q X+T X:=by
    by_cases hx:X∈K
    · have h1:1≤l X:=hL.trans (hRate X hx)
      have h2:1≤l X^2:=by nlinarith
      have he : F X=‖v X‖^2+Y X:=by
        unfold F nativePreparedFieldEnergy4
        rw [mul_add,←nativeWeightedYEnergy_eq4 P δ η τ t₀ a N X]
        change _=‖nativePreparedWeight4 S g δ η τ t₀ a N X • nativePreparedWFrame4 P X‖^2+Y X
        rw [nativeNorm_smul_sq5]
      have hY0:0≤Y X:=by unfold Y nativeWeightedYEnergy4; positivity
      rw [he]
      change _≤l X^2*‖v X‖^2+l X^2*Y X
      have h3:=mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v X‖)
      have h4:=mul_le_mul_of_nonneg_right h2 hY0
      linarith only [h3,h4]
    · rw [hF0 X hx]
      exact add_nonneg (by unfold Q nativeWeightedMass4; positivity) (by unfold T nativeWeightedTransportMass4 nativeWeightedYEnergy4; positivity)
  have hFI:=nativeEnergyIntegral_mono4 hi.field (nativeEnergyIntegrable_add4 hi.mass hi.t) hField
  rw [nativeEnergyIntegral_add4 hi.mass hi.t] at hFI
  change nativeEnergyIntegral4 S F≤QI+TI at hFI
  have hFbound:nativeEnergyIntegral4 S F≤Cabs*RI:=by rw [←hQsplit] at hFI; linarith only [hFI,hAbsI,hE,hJ]
  have hFband:nativeEnergyIntegral4 S F=∫ X in K,nativeLimitCutoffEnergy5 S g δ η τ t₀ a N (nativePreparedFieldEnergy4 P) X:=by
    rw [nativeEnergyIntegral_signed_eq_set4 (fun X hx=>hF0 X (fun h=>hx (hKS h)))]
    calc
      _=∫ X in nativeSignedShell4 S,nativeLimitWeighted5 S g δ η τ t₀
          (fun Y=>nativeLimitCutoff4 S g a N Y^2*nativePreparedFieldEnergy4 P Y) X:=by
        apply setIntegral_congr_fun (nativeSignedShell_open4 S).measurableSet
        intro X _
        unfold F nativePreparedWeight4 nativeLimitWeighted5
        ring
      _=_:=nativeLimitCutoff_integral_eq_band5 D δ η τ t₀ a N (nativePreparedFieldEnergy4 P) hsmall
  exact hFband ▸ hFbound

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

