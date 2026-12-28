/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeWeightedIKCutoffClosure5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKLimitSetup5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCappedReferenceLower5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

/-- The actual physical Carleman estimate, on an unbounded sequence
of genuine arithmetic cap rates. The selected outer radius and all
constants are independent of the inner cutoff location. -/
theorem nativePreparedIK_carleman_estimates5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ δ η t₀ a C,0≤δ∧δ<1/2∧a≤t₀∧0≤C∧
      ∀ T : ℝ,∃ τ≥T,0<τ∧capLogRadius5 η τ≤t₀∧
        NativeLimitCarlemanEstimate5 S g δ η τ t₀ a C (nativePreparedFieldEnergy4 P) (nativePreparedEnergy4 P) := by
  obtain ⟨b,δ,c,hb,hbδ,hδ,hc,hLower⟩:=nativeCappedReferenceRellich_lower4 (n:=3) D hΩ hIrr hsub hAs hBs hA hB
  have hδ₀ : 0≤δ:=by linarith
  have hb' : b≤1:=by linarith
  obtain ⟨rcap,hrcap,Cmean,hCmean,hCap⟩:=nativePreparedIK_cap_estimate5 D hAs hBs hA hB hΩ hIrr hδ₀
  obtain ⟨rsrc,Csrc,hrsrc,hrsrc',hCsrc,hSource⟩:=nativeWeightedIK_sources_uniform4 D P hΩ hsub hAs hBs hA hB
  obtain ⟨ε,hε,L,hL,Cabs,hCabs,hAbs⟩:=nativeWeightedIK_integral_absorb5 hc hCmean hCsrc
  obtain ⟨rlow,hrlow,hrlow',lam₀,hlam₀,hLow⟩:=hLower ε hε
  let r₁:=min rcap (min rsrc rlow)
  have hr₁:0<r₁:=lt_min hrcap (lt_min hrsrc hrlow)
  let t₀:ℝ:=0
  obtain ⟨a,ha,hSmall⟩:=nativeLimit_outer_small_radius_exists5 D t₀ hr₁
  have hsmall (X : Vec4) (hx : X∈S.U_shell) (hr : |calR4 S g X|≤Real.exp (a+1)) :
      X∈compactNativeShell S:=(hSmall X hx hr).1
  obtain ⟨η,hη,hArith⟩:=hCap ε hε
  let L':=max L lam₀
  obtain ⟨T₀,hT₀,hFloor⟩:=nativeCappedRate_large_floor5 D hδ₀ hδ hη t₀ L'
  obtain ⟨Krem,hKrem,hRemainder⟩:=nativeWeightedRemainder_integral_le4 D P
  refine ⟨δ,η,t₀,a,Cabs*Krem,hδ₀,hδ,by linarith [ha],mul_nonneg hCabs hKrem,?_⟩
  intro T
  let M:=max T T₀
  have hM:0<M:=hT₀.trans_le (le_max_right _ _)
  obtain ⟨τ,hτM,hτ,hcapτ⟩:=hArith M hM
  obtain ⟨_,hcapLog,hRateAll⟩:=hFloor τ ((le_max_right T T₀).trans hτM)
  refine ⟨τ,(le_max_left T T₀).trans hτM,hτ,hcapLog,?_⟩
  unfold NativeLimitCarlemanEstimate5
  obtain ⟨n,hn⟩:=exists_nat_ge (1-a)
  filter_upwards [eventually_ge_atTop n] with N hN
  have hN':1-(N:ℝ)≤a:=by
    have hnN : (n:ℝ)≤N:=by exact_mod_cast hN
    linarith
  let K:=nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  have hK (X : Vec4) (hx : X∈K):X∈nativeSignedShell4 S:=nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1) hx
  have hKsmall (X : Vec4) (hx : X∈K):|S.r_fn X|<r₁:=(hSmall X (hK X hx).1 hx.2.2).2
  have hRate (X : Vec4) (hx : X∈K):L'≤nativeCappedRate4 S g δ η τ X:=
    hRateAll X (hK X hx) (((nativeLimitBand_mem_iff5 S g (-(N:ℝ)) (a+1) X).1 hx).2.2.2.trans ha)
  have hCap' := hcapτ P t₀ a N hsmall
    (fun X hx=>(hKsmall X hx).le.trans (min_le_left _ _))
    (fun X hx=>hL.trans ((le_max_left _ _).trans (hRate X hx)))
  let H:=nativeReferencePrincipal5 S (nativeNormalizedPrincipal5 S g A B)
  have hv:=nativePreparedWeightedW_smoothOn4 D P δ η τ t₀ a N
  have hLow' (X : Vec4) (hx : X∈K) :
      let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
      let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v X
      let Q:=nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) v X
      let J:=nativeWeightedMultiplierEnergy4 S g Ω₁ Ω₂ H (nativeCappedRate4 S g δ η τ) v X
      c*(E+(if |calR4 S g X|≤Real.exp 1*η/τ^2 then 0 else Q))+J-
        2*(if |calR4 S g X|≤Real.exp 1*η/τ^2 then Q else 0)-ε*Q≤
        nativeCappedReferenceInterior4 S g Ω₁ Ω₂ H b δ η τ v X :=
    hLow η hη τ hτ X (hK X hx)
      ((hKsmall X hx).trans_le ((min_le_right rcap _).trans (min_le_right rsrc rlow)))
      ((le_max_right L lam₀).trans (hRate X hx)) _
      (hv.contDiffAt ((nativeSignedShell_open4 S).mem_nhds (hK X hx)))
  have hSource' (X : Vec4) (hx : X∈K) :
      let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
      let E:=nativeWeightedJetEnergy4 S g Ω₁ Ω₂ v X
      let Q:=nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) v X
      let Y:=nativeWeightedYEnergy4 P δ η τ t₀ a N X
      let R:=nativeWeightedRemainder4 P δ η τ t₀ a N X
      ‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X‖^2≤Csrc*(E+Q+Y+R) ∧
      nativeWeightedYSourceEnergy4 P δ η τ t₀ a N X≤Csrc*(E+Q+Y+R) ∧
      ‖nativeWeightedYSource4 P δ η τ t₀ a N .B X‖^2≤Csrc*(Y+R) :=
    hSource δ η τ t₀ a N X (hK X hx)
      ((hKsmall X hx).trans_le ((min_le_right rcap _).trans (min_le_left rsrc rlow)))
      (hL.trans ((le_max_left _ _).trans (hRate X hx)))
  have hest:=nativeWeightedIK_cutoff_energy5 D P hAs hBs hA hB b δ η τ t₀ a N hb.le hb'
    hL hτ hδ₀ hCsrc hsmall hN' (fun X hx=>(le_max_left L lam₀).trans (hRate X hx))
    hLow' hSource' hCap' hAbs
  exact hest.trans ((mul_le_mul_of_nonneg_left (hRemainder δ η τ t₀ a N hsmall hN') hCabs).trans_eq (by ring))

/-- True physical vanishing of the prepared deformation, modified
curvature and their weighted transport fields on a two-sided collar.
This is the output consumed by the independent geometric rigidity
packaging, not a scalar model continuation statement. -/
theorem nativePreparedIK_field_vanishes5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (hΩ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ r>0,r≤S.r₀/2∧∀ X∈nativeSignedShell4 S,|S.r_fn X|<r→nativePreparedFieldEnergy4 P X=0 := by
  obtain ⟨δ,η,t₀,a,C,hδ,hδ',ha,hC,hest⟩:=nativePreparedIK_carleman_estimates5 D P hΩ hIrr hsub hAs hBs hA hB
  have hvan {X : Vec4} (hX : X∈smallerNativeShell S) (hs : X∈nativeSignedShell4 S)
      (ht : nativeCalibratedLog4 S g X<a):nativePreparedFieldEnergy4 P X=0 :=
    nativeLimit_energy_vanishes5 D hδ hδ' ha hC
      (nativePreparedFieldEnergy_continuousOn4 D P) (nativePreparedEnergy_continuousOn4 D P)
      (fun X _=>nativePreparedFieldEnergy_nonneg4 P X) (fun X _=>nativePreparedEnergy_nonneg4 P X)
      (nativePreparedEnergy_flat_for_limit5 D P) hest hX hs ht
  have hΓ : ContinuousOn (fun X=>(collingFactor4 S g X)⁻¹) (compactNativeShell S):=
    ((contDiffOn_collingFactor4 D).continuousOn.inv₀ (fun X _=>(collingFactor4_pos S g X).ne')).mono
      (compactNativeShell_subset S)
  obtain ⟨M,hM⟩:=(compactNativeShell_compact S).exists_bound_of_continuousOn hΓ
  let K:=1+|M|
  have hK:0<K:=by positivity
  let r:=min (S.r₀/2) (Real.exp a/(2*K))
  have hr:0<r:=lt_min (by linarith [S.hr₀]) (by positivity)
  refine ⟨r,hr,min_le_left _ _,?_⟩
  intro X hx hrX
  have hr₀:|S.r_fn X|<S.r₀/2:=hrX.trans_le (min_le_left _ _)
  have hX: X∈smallerNativeShell S:=
    ⟨hx.1,by have h:=abs_lt.mp hr₀; exact ⟨by linarith [h.1],h.2⟩⟩
  have hKX:=smallerNativeShell_subset_compact S hX
  have hΓbound : |(collingFactor4 S g X)⁻¹|≤K:=(hM X hKX).trans ((le_abs_self M).trans (by unfold K; linarith))
  have hsmall:|S.r_fn X|<Real.exp a/(2*K):=hrX.trans_le (min_le_right _ _)
  have hρsmall: |calR4 S g X|<Real.exp a:=by
    unfold calR4
    rw [div_eq_mul_inv,abs_mul]
    calc
      _ ≤ |S.r_fn X| * K :=mul_le_mul_of_nonneg_left hΓbound (abs_nonneg _)
      _<(Real.exp a/(2*K))*K:=mul_lt_mul_of_pos_right hsmall hK
      _=Real.exp a/2:=by field_simp [hK.ne']
      _<Real.exp a:=by linarith [Real.exp_pos a]
  have ht:nativeCalibratedLog4 S g X<a:=by
    unfold nativeCalibratedLog4
    rw [←Real.log_abs]
    exact (Real.log_lt_iff_lt_exp (abs_pos.mpr (div_ne_zero hx.2 (collingFactor4_pos S g X).ne'))).2 hρsmall
  exact hvan hX hx ht

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

