/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeWeightedIKCompact5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

def nativeEnergyIntegral4 (S : CompactT2HorizonShell3) (f : Vec4→ℝ) : ℝ :=
  ∫ X,nativeLogDensity4 S X*f X

abbrev NativeEnergyIntegrable4 (S : CompactT2HorizonShell3) (f : Vec4→ℝ) : Prop :=
  Integrable (fun X=>nativeLogDensity4 S X*f X)

lemma nativeLogDensity_nonneg4 (S : CompactT2HorizonShell3) (X : Vec4) :
    0≤nativeLogDensity4 S X:=inv_nonneg.mpr (abs_nonneg _)

lemma nativeEnergyIntegral_nonneg4 {f : Vec4→ℝ} (h : ∀ X,0≤f X) :
    0≤nativeEnergyIntegral4 S f:=integral_nonneg fun X=>mul_nonneg (nativeLogDensity_nonneg4 S X) (h X)

lemma nativeEnergyIntegral_mono4 {f g : Vec4→ℝ} (hf : NativeEnergyIntegrable4 S f)
    (hg : NativeEnergyIntegrable4 S g) (h : ∀ X,f X≤g X) :
    nativeEnergyIntegral4 S f≤nativeEnergyIntegral4 S g :=
  integral_mono hf hg fun X=>mul_le_mul_of_nonneg_left (h X) (nativeLogDensity_nonneg4 S X)

lemma nativeEnergyIntegral_add4 {f g : Vec4→ℝ} (hf : NativeEnergyIntegrable4 S f)
    (hg : NativeEnergyIntegrable4 S g) :
    nativeEnergyIntegral4 S (fun X=>f X+g X)=nativeEnergyIntegral4 S f+nativeEnergyIntegral4 S g := by
  unfold nativeEnergyIntegral4
  simp_rw [mul_add]
  exact integral_add hf hg

lemma nativeEnergyIntegral_const_mul4 (S : CompactT2HorizonShell3) (a : ℝ) (f : Vec4→ℝ) :
    nativeEnergyIntegral4 S (fun X=>a*f X)=a*nativeEnergyIntegral4 S f := by
  unfold nativeEnergyIntegral4
  have he : (fun X=>nativeLogDensity4 S X*(a*f X))=fun X=>a*(nativeLogDensity4 S X*f X):=funext fun X=>by ring
  rw [he,integral_const_mul]

lemma nativeEnergyIntegrable_add4 {f g : Vec4→ℝ} (hf : NativeEnergyIntegrable4 S f)
    (hg : NativeEnergyIntegrable4 S g) : NativeEnergyIntegrable4 S (fun X=>f X+g X) := by
  change Integrable (fun X : Vec4=>nativeLogDensity4 S X*(f X+g X))
  have he : (fun X=>nativeLogDensity4 S X*(f X+g X))=
      (fun X=>nativeLogDensity4 S X*f X)+(fun X=>nativeLogDensity4 S X*g X) := funext fun X=>by
        change _=nativeLogDensity4 S X*f X+nativeLogDensity4 S X*g X
        ring
  rw [he]
  exact hf.add hg

lemma nativeEnergyIntegrable_const_mul4 {f : Vec4→ℝ} (hf : NativeEnergyIntegrable4 S f) (a : ℝ) :
    NativeEnergyIntegrable4 S (fun X=>a*f X) := by
  have h : (fun X=>nativeLogDensity4 S X*(a*f X))=fun X=>a*(nativeLogDensity4 S X*f X) := funext fun X=>by ring
  change Integrable (fun X : Vec4=>nativeLogDensity4 S X*(a*f X))
  rw [h]
  exact hf.const_mul a

def nativeWeightedMass4 (l : Vec4→ℝ) (v : Vec4→NativeTensorFibre5 3) (X : Vec4) : ℝ :=
  (l X)^2*‖v X‖^2

def nativeWeightedTransportMass4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : ℝ :=
  (nativeCappedRate4 S g δ η τ X)^2*nativeWeightedYEnergy4 P δ η τ t₀ a N X

def nativeWeightedBMass4 (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) (X : Vec4) : ℝ :=
  (nativeCappedRate4 S g δ η τ X)^2*‖nativePreparedWeightedY4 P δ η τ t₀ a N .B X‖^2

def nativeWeightedMultiplierEnergy4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (H : Sym2Field5) (l : Vec4→ℝ) (v : Vec4→NativeTensorFibre5 3) (X : Vec4) : ℝ :=
  l X*‖nativeReferenceMultiplierDeriv4 S g a b H v X‖^2

def nativeWeightedPairing4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (H : Sym2Field5) (b δ η τ : ℝ) (v : Vec4→NativeTensorFibre5 3) (X : Vec4) : ℝ :=
  ⟪nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X,
    nativeReferenceMultiplierDeriv4 S g Ω₁ Ω₂ H v X-b • v X⟫_ℝ

/-- The actual weighted energies and sources, all with genuine
compact support in the same signed shell. -/
structure NativeWeightedIKIntegrability5 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (H : Sym2Field5) (b δ η τ t₀ a : ℝ) (N : ℕ) : Prop where
  jet : NativeEnergyIntegrable4 S (nativeWeightedJetEnergy4 S g Ω₁ Ω₂ (nativePreparedWeightedW4 P δ η τ t₀ a N))
  mass : NativeEnergyIntegrable4 S (nativeWeightedMass4 (nativeCappedRate4 S g δ η τ) (nativePreparedWeightedW4 P δ η τ t₀ a N))
  y : NativeEnergyIntegrable4 S (nativeWeightedYEnergy4 P δ η τ t₀ a N)
  t : NativeEnergyIntegrable4 S (nativeWeightedTransportMass4 P δ η τ t₀ a N)
  bmass : NativeEnergyIntegrable4 S (nativeWeightedBMass4 P δ η τ t₀ a N)
  ysrc : NativeEnergyIntegrable4 S (nativeWeightedYSourceEnergy4 P δ η τ t₀ a N)
  bsrc : NativeEnergyIntegrable4 S (fun X=>‖nativeWeightedYSource4 P δ η τ t₀ a N .B X‖^2)
  psrc : NativeEnergyIntegrable4 S (fun X=>‖nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ (nativePreparedWeightedW4 P δ η τ t₀ a N) X‖^2)
  remainder : NativeEnergyIntegrable4 S (nativeWeightedRemainderShell4 P δ η τ t₀ a N)
  multiplier : NativeEnergyIntegrable4 S (nativeWeightedMultiplierEnergy4 S g Ω₁ Ω₂ H (nativeCappedRate4 S g δ η τ) (nativePreparedWeightedW4 P δ η τ t₀ a N))
  pairing : NativeEnergyIntegrable4 S (nativeWeightedPairing4 S g Ω₁ Ω₂ H b δ η τ (nativePreparedWeightedW4 P δ η τ t₀ a N))
  field : NativeEnergyIntegrable4 S (fun X=>(nativePreparedWeight4 S g δ η τ t₀ a N X)^2*nativePreparedFieldEnergy4 P X)

theorem nativeWeightedIK_integrability5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    (b δ η τ t₀ a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→X∈compactNativeShell S)
    (hN : 1-(N:ℝ)≤a) :
    NativeWeightedIKIntegrability5 P H b δ η τ t₀ a N := by
  let U:=nativeSignedShell4 S
  let K:=nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  let v:=nativePreparedWeightedW4 P δ η τ t₀ a N
  let y : ∀ {n : ℕ},IKTransportEquation5 n→Vec4→NativeTensorFibre5 n :=
    fun q=>nativePreparedWeightedY4 P δ η τ t₀ a N q
  let l:=nativeCappedRate4 S g δ η τ
  let w:=nativeReferenceMultiplierDeriv4 S g Ω₁ Ω₂ H v
  let op:=nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v
  have hK:=nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)
  have hKS:=nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1)
  have integ {f : Vec4→ℝ} (hc : ContinuousOn f U) (hz : ∀ X∉K,f X=0) :
      NativeEnergyIntegrable4 S f:=nativeWeightedCompact_integrable4 hK hKS hc hz
  have hv:=nativePreparedWeightedW_smoothOn4 D P δ η τ t₀ a N
  have hvS:tsupport v⊆K:=nativePreparedWeightedSection_tsupport4 D δ η τ t₀ a N (nativePreparedWFrame4 P) hsmall
  have hyS {n : ℕ} (q : IKTransportEquation5 n):tsupport (y q)⊆K:=
    nativePreparedWeightedSection_tsupport4 D δ η τ t₀ a N (nativePreparedYFrame4 P q) hsmall
  have hz0 (i : Fin 5) (X : Vec4) (hx : X∉K) :
      nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i) (nativeReferenceSpin4 S g Ω₁ Ω₂ i) v X=0:=
    nativeBundleDirectional_zero_off4 _ _ (fun h=>hx (hvS h))
  have hv0 (X : Vec4) (hx : X∉K):v X=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hvS h))
  have hy0 {n : ℕ} (q : IKTransportEquation5 n) (X : Vec4) (hx : X∉K):y q X=0:=
    image_eq_zero_of_notMem_tsupport (fun h=>hx (hyS q h))
  have hys0 {n : ℕ} (q : IKTransportEquation5 n) (X : Vec4) (hx : X∉K):
      nativeWeightedYSource4 P δ η τ t₀ a N q X=0:=
    image_eq_zero_of_notMem_tsupport (fun h=>hx (hyS q (nativeWeightedYSource_tsupport4 P δ η τ t₀ a N q h)))
  have hw0 (X : Vec4) (hx : X∉K):w X=0:=nativeBundleDirectional_zero_off4 _ _ (fun h=>hx (hvS h))
  have hop0 (X : Vec4) (hx : X∉K):op X=0:=nativeCappedReferenceOperator_zero_off4 H δ η τ (fun h=>hx (hvS h))
  have hY0 (X : Vec4) (hx : X∉K):nativeWeightedYEnergy4 P δ η τ t₀ a N X=0:=by
    unfold nativeWeightedYEnergy4
    change ‖y .B X‖^2+‖y .Bd X‖^2+‖y .P X‖^2+‖y .dB X‖^2+‖y .dBd X‖^2+‖y .dP X‖^2=_
    simp only [hy0 _ X hx,norm_zero,zero_pow (by decide : 2≠0),zero_add]
  have hYsrc0 (X : Vec4) (hx : X∉K):nativeWeightedYSourceEnergy4 P δ η τ t₀ a N X=0:=by
    unfold nativeWeightedYSourceEnergy4
    simp only [hys0 _ X hx,norm_zero,zero_pow (by decide : 2≠0),zero_add]
  have hl:ContinuousOn l U:=(nativeCappedRate_contDiff_one4 D δ η τ).continuousOn
  have hw:ContinuousOn w U:=(nativeReferenceMultiplierDeriv_contDiff_one4 D hH hv).continuousOn
  have hop:=nativeCappedReferenceOperator_continuousOn4 D hH δ η τ hv
  have hY:=nativeWeightedYEnergy_continuousOn4 D P δ η τ t₀ a N
  refine ⟨?_,?_,integ hY hY0,?_,?_,integ (nativeWeightedYSourceEnergy_continuousOn4 D P δ η τ t₀ a N) hYsrc0,
    ?_,?_,?_,?_,?_,?_⟩
  · apply integ
    · exact continuousOn_finsetSum _ fun i _=>(nativeWeightedReferenceJet_contDiff_one4 D hv i).continuousOn.norm.pow 2
    · intro X hx
      unfold nativeWeightedJetEnergy4
      exact Finset.sum_eq_zero fun i _=>by rw [hz0 i X hx,norm_zero,zero_pow (by decide : 2≠0)]
  · exact integ ((hl.pow 2).mul (hv.continuousOn.norm.pow 2)) (fun X hx=>by
      unfold nativeWeightedMass4; change l X^2*‖v X‖^2=0; rw [hv0 X hx,norm_zero]; ring)
  · exact integ ((hl.pow 2).mul hY) (fun X hx=>by unfold nativeWeightedTransportMass4; rw [hY0 X hx,mul_zero])
  · exact integ ((hl.pow 2).mul ((nativePreparedWeightedY_smoothOn4 D P δ η τ t₀ a N .B).continuousOn.norm.pow 2))
      (fun X hx=>by unfold nativeWeightedBMass4; change l X^2*‖y .B X‖^2=0; rw [hy0 .B X hx,norm_zero]; ring)
  · exact integ ((nativeWeightedYSource_continuousOn4 D P δ η τ t₀ a N .B).norm.pow 2)
      (fun X hx=>by rw [hys0 .B X hx,norm_zero]; norm_num)
  · exact integ (hop.norm.pow 2) (fun X hx=>by change ‖op X‖^2=0; rw [hop0 X hx,norm_zero]; norm_num)
  · exact integ (nativeWeightedRemainderShell_continuousOn4 D P δ η τ t₀ a N)
      (fun X hx=>nativeWeightedRemainderShell_zero_off4 D P δ η τ t₀ a N hsmall hN hx)
  · exact integ (hl.mul (hw.norm.pow 2)) (fun X hx=>by unfold nativeWeightedMultiplierEnergy4; change l X*‖w X‖^2=0; rw [hw0 X hx,norm_zero]; ring)
  · exact integ (hop.inner (hw.sub (hv.continuousOn.const_smul b)))
      (fun X hx=>by unfold nativeWeightedPairing4; change ⟪op X,w X-b • v X⟫_ℝ=0; simp [hop0 X hx])
  · exact integ (((nativePreparedWeight_smoothOn4 D δ η τ t₀ a N).continuousOn.pow 2).mul
      (nativePreparedFieldEnergy_continuousOn4 D P)) (fun X hx=>by
        have hχ: nativeLimitCutoff4 S g a N X=0:=image_eq_zero_of_notMem_tsupport
          (fun h=>hx (nativeLimitCutoff4_support5 D a N hsmall h))
        simp [nativePreparedWeight4,hχ])

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

