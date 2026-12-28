/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKWeightedSources5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma nativePreparedWeightedSection_tsupport4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (u : Vec4→E)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→X∈compactNativeShell S) :
    tsupport (fun X=>nativePreparedWeight4 S g δ η τ t₀ a N X • u X)⊆nativeLimitBand5 S g (-(N:ℝ)) (a+1) := by
  apply (nativeTsupport_of_zero_off4 (f:=nativeLimitCutoff4 S g a N) (g:=fun X=>nativePreparedWeight4 S g δ η τ t₀ a N X • u X) (fun X hx=>?_)).trans
    (nativeLimitCutoff4_support5 D a N hsmall)
  simp [nativePreparedWeight4,image_eq_zero_of_notMem_tsupport hx]

lemma nativePreparedWeightedSection_hasCompactSupport4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) (u : Vec4→E)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→X∈compactNativeShell S) :
    HasCompactSupport (fun X=>nativePreparedWeight4 S g δ η τ t₀ a N X • u X) :=
  (nativeLimitBand_compact5 D _ _).of_isClosed_subset (isClosed_tsupport _) (nativePreparedWeightedSection_tsupport4 D δ η τ t₀ a N u hsmall)

lemma nativeWeightedYSource_tsupport4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) {n : ℕ} (q : IKTransportEquation5 n) :
    tsupport (nativeWeightedYSource4 P δ η τ t₀ a N q)⊆
      tsupport (nativePreparedWeightedY4 P δ η τ t₀ a N q) :=
  nativeTsupport_of_zero_off4 fun X hx=>by
    unfold nativeWeightedYSource4
    rw [nativeEulerDerivative_zero_off4 S hx,image_eq_zero_of_notMem_tsupport hx,smul_zero,add_zero]

lemma nativeWeightedYSource_continuousOn4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) {n : ℕ} (q : IKTransportEquation5 n) :
    ContinuousOn (nativeWeightedYSource4 P δ η τ t₀ a N q) (nativeSignedShell4 S) := by
  have hv:=nativePreparedWeightedY_smoothOn4 D P δ η τ t₀ a N q
  exact (nativeEulerDerivative_continuousOn4 S (hv.of_le (by norm_num))).add
    ((nativeCappedRate_contDiff_one4 D δ η τ).continuousOn.smul hv.continuousOn)

lemma nativeWeightedYEnergy_continuousOn4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) :
    ContinuousOn (nativeWeightedYEnergy4 P δ η τ t₀ a N) (nativeSignedShell4 S) := by
  have hc {n : ℕ} (q : IKTransportEquation5 n) :=
    (nativePreparedWeightedY_smoothOn4 D P δ η τ t₀ a N q).continuousOn.norm.pow 2
  exact (((((hc .B).add (hc .Bd)).add (hc .P)).add (hc .dB)).add (hc .dBd)).add (hc .dP)

lemma nativeWeightedYSourceEnergy_continuousOn4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) :
    ContinuousOn (nativeWeightedYSourceEnergy4 P δ η τ t₀ a N) (nativeSignedShell4 S) := by
  have hc {n : ℕ} (q : IKTransportEquation5 n) :=
    (nativeWeightedYSource_continuousOn4 D P δ η τ t₀ a N q).norm.pow 2
  exact (((((hc .B).add (hc .Bd)).add (hc .P)).add (hc .dB)).add (hc .dBd)).add (hc .dP)

lemma nativeWeightedReferenceJet_contDiff_one4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {v : Vec4→NativeTensorFibre5 3} (hv : ContDiffOn ℝ 2 v (nativeSignedShell4 S)) (i : Fin 5) :
    ContDiffOn ℝ 1 (nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i)
      (nativeReferenceSpin4 S g Ω₁ Ω₂ i) v) (nativeSignedShell4 S) :=
  nativeBundleDirectional_contDiff_one4 (nativeSignedShell_open4 S) ((nativeReferenceBase_smooth4 D i).of_le (by simp))
    ((nativeReferenceSpin_smooth4 D i).of_le (by simp)) hv

lemma nativeReferenceMultiplierDeriv_contDiff_one4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    {v : Vec4→NativeTensorFibre5 3} (hv : ContDiffOn ℝ 2 v (nativeSignedShell4 S)) :
    ContDiffOn ℝ 1 (nativeReferenceMultiplierDeriv4 S g Ω₁ Ω₂ H v) (nativeSignedShell4 S) := by
  have he : nativeReferenceMultiplierDeriv4 S g Ω₁ Ω₂ H v=
      fun X=>∑ i,nativeMultiplierCoefficient4 S H i X • nativeBundleDirectional4
        (nativeReferenceBase4 S g Ω₁ Ω₂ i) (nativeReferenceSpin4 S g Ω₁ Ω₂ i) v X :=
    funext fun X=>nativeBundleMultiplier_directional4 _ _ _ _ _
  rw [he]
  exact ContDiffOn.sum fun i _=>(((nativeMultiplierCoefficient_smooth4 hH i).of_le (by simp)).mono
    fun _ hx=>hx.1).smul (nativeWeightedReferenceJet_contDiff_one4 D hv i)

lemma nativeCappedReferenceOperator_continuousOn4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {H : Sym2Field5} (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5)
    (δ η τ : ℝ) {v : Vec4→NativeTensorFibre5 3}
    (hv : ContDiffOn ℝ 2 v (nativeSignedShell4 S)) :
    ContinuousOn (nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v) (nativeSignedShell4 S) := by
  let U:=nativeSignedShell4 S
  let μ:=nativeLogDensity4 S
  let V:=nativeReferenceBase4 S g Ω₁ Ω₂
  let J:=nativeReferenceSpin4 (n:=3) S g Ω₁ Ω₂
  let c:=nativeMultiplierCoefficient4 S H
  let W:=nativeBundleMultiplierBase4 V c
  let K:=nativeBundleMultiplierSpin4 J c
  let l:=nativeCappedRate4 S g δ η τ
  let h:=nativeMultiplierRadial4 S H
  let r:=nativeCappedRateDerivative4 S g δ η τ
  let F:=nativeReferenceSliceFlux5 S g Ω₁ Ω₂ H v
  have hV (i : Fin 5):ContDiffOn ℝ 1 (V i) U:=(nativeReferenceBase_smooth4 D i).of_le (by simp)
  have hJ (i : Fin 5):ContDiffOn ℝ 1 (J i) U:=(nativeReferenceSpin_smooth4 D i).of_le (by simp)
  have hc (i : Fin 5):ContDiffOn ℝ 1 (c i) U:=((nativeMultiplierCoefficient_smooth4 hH i).of_le (by simp)).mono fun _ hx=>hx.1
  have hW : ContDiffOn ℝ 1 W U:=ContDiffOn.sum fun i _=>(hc i).smul (hV i)
  have hμ:ContDiffOn ℝ 1 μ U:=(nativeLogDensity_smooth4 S).of_le (by simp)
  have hF (i : Fin 5):ContDiffOn ℝ 1 (F i) U:=ContDiffOn.sum fun j _=>
    ((((hH i j).comp embedSection_smooth.contDiffOn (embedSection_maps S)).of_le (by simp)).mono fun _ hx=>hx.1).smul
      (nativeWeightedReferenceJet_contDiff_one4 D hv j)
  have hdiv := nativeBundleDivergence_continuousOn4 (nativeSignedShell_open4 S) hμ hV
    (fun i=>(hJ i).continuousOn) hF (fun _ hx=>(nativeLogDensity_pos4 S hx).ne')
  have hj := nativeWeightedVectorDivergence_continuousOn4 (nativeSignedShell_open4 S) hμ hW
    (fun _ hx=>(nativeLogDensity_pos4 S hx).ne')
  have hl:ContinuousOn l U:=(nativeCappedRate_contDiff_one4 D δ η τ).continuousOn
  have hh:ContinuousOn h U:=(nativeMultiplierRadial_smooth4 hH).continuousOn.mono fun _ hx=>hx.1
  have hr:ContinuousOn r U:=nativeCappedRateDerivative_continuousOn4 D δ η τ
  have hw:ContinuousOn (nativeBundleDirectional4 W K v) U:=(nativeReferenceMultiplierDeriv_contDiff_one4 D hH hv).continuousOn
  change ContinuousOn (fun X=>nativeBundleDivergence4 μ V J F X+(2*l X) • nativeBundleDirectional4 W K v X+
    (l X^2*h X+r X*h X+l X*nativeWeightedVectorDivergence4 μ W X) • v X) U
  exact (hdiv.add ((continuousOn_const.mul hl).smul hw)).add
    ((((hl.pow 2).mul hh).add (hr.mul hh) |>.add (hl.mul hj)).smul hv.continuousOn)

lemma nativeCappedReferenceOperator_zero_off4
    (H : Sym2Field5) (δ η τ : ℝ) {v : Vec4→NativeTensorFibre5 3} {X : Vec4} (hx : X∉tsupport v) :
    nativeCappedReferenceOperator4 S g Ω₁ Ω₂ H δ η τ v X=0 := by
  let V:=nativeReferenceBase4 S g Ω₁ Ω₂
  let J:=nativeReferenceSpin4 (n:=3) S g Ω₁ Ω₂
  let z:=fun i=>nativeBundleDirectional4 (V i) (J i) v
  let F:=nativeReferenceSliceFlux5 S g Ω₁ Ω₂ H v
  have hF (i : Fin 5):tsupport (F i)⊆tsupport v:=nativeTsupport_of_zero_off4 fun Y hy=>by
    unfold F nativeReferenceSliceFlux5
    exact Finset.sum_eq_zero fun j _=>by rw [nativeBundleDirectional_zero_off4 _ _ hy,smul_zero]
  have hdiv:=nativeBundleDivergence_zero_off4 (nativeLogDensity4 S) V J (F:=F) (fun i hi=>hx (hF i hi))
  unfold nativeCappedReferenceOperator4
  dsimp only
  change nativeBundleDivergence4 _ V J F X+_+_=0
  rw [hdiv,nativeBundleDirectional_zero_off4 _ _ hx,image_eq_zero_of_notMem_tsupport hx]
  simp

lemma nativeWeightedCompact_integrable4 {K : Set Vec4} (hK : IsCompact K) (hKS : K⊆nativeSignedShell4 S)
    {f : Vec4→ℝ} (hf : ContinuousOn f (nativeSignedShell4 S)) (hzero : ∀ X∉K,f X=0) :
    Integrable (fun X=>nativeLogDensity4 S X*f X) :=
  nativeIntegrable_of_compact_shell_support4 S hK hKS ((nativeLogDensity_smooth4 S).continuousOn.mul hf)
    (fun X hx=>by rw [hzero X hx,mul_zero])

lemma nativeWeightedIntegral_signed_eq4 {f : Vec4→ℝ} (h : ∀ X∉nativeSignedShell4 S,f X=0) :
    (∫ X,f X) = ∫ X in nativeSignedShell4 S,f X := by
  rw [←integral_indicator (nativeSignedShell_open4 S).measurableSet]
  congr 1
  funext X
  by_cases hx:X∈nativeSignedShell4 S
  · simp [hx]
  · simp [hx,h X hx]

/-- Transition energy extended by zero outside the actual punctured
shell. This prevents evaluating a singular radial coordinate at the
horizon or at a point outside the shell. -/
def nativeWeightedRemainderShell4 (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ) : Vec4→ℝ :=
  (nativeSignedShell4 S).indicator (nativeWeightedRemainder4 P δ η τ t₀ a N)

lemma nativeWeightedRemainderShell_continuousOn4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ) :
    ContinuousOn (nativeWeightedRemainderShell4 P δ η τ t₀ a N) (nativeSignedShell4 S) := by
  have hdχ:=nativeLimitCutoffRate_smoothOn4 D a N
  have hddχ : ContinuousOn (nativeLimitCutoffRateDerivative4 S g a N) (nativeSignedShell4 S) :=
    ((contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp (nativeLogCutoff_smooth5 a N)).2)).2.continuous).comp_continuousOn
      (nativeCalibratedLog_smooth4 D).continuousOn
  have h : ContinuousOn (nativeWeightedRemainder4 P δ η τ t₀ a N) (nativeSignedShell4 S) :=
    (((nativeCappedAmplitude_contDiff_two4 D δ η τ t₀).continuousOn.pow 2).mul
      ((hdχ.continuousOn.pow 2).add (hddχ.pow 2))).mul (nativePreparedEnergy_continuousOn4 D P)
  exact h.congr (fun X hx=>by simp [nativeWeightedRemainderShell4,hx])

lemma nativeWeightedRemainderShell_zero_off4
    (_D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) (δ η τ t₀ a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→X∈compactNativeShell S)
    (hN : 1-(N:ℝ)≤a) {X : Vec4} (hx : X∉nativeLimitBand5 S g (-(N:ℝ)) (a+1)) :
    nativeWeightedRemainderShell4 P δ η τ t₀ a N X=0 := by
  by_cases hs:X∈nativeSignedShell4 S
  · have ht : nativeCalibratedLog4 S g X∉Icc (-(N:ℝ)) (1-(N:ℝ))∪Icc a (a+1) := by
      intro h
      have hl : -(N:ℝ)≤nativeCalibratedLog4 S g X:=by rcases h with hh|hh <;> exact (by linarith [hh.1,hN])
      have hu : nativeCalibratedLog4 S g X≤a+1:=by rcases h with hh|hh <;> exact (by linarith [hh.2,hN])
      apply hx
      rw [nativeLimitBand_eq_signed_annulus5 (a:=a) le_rfl hsmall]
      exact ⟨hs,hl,hu⟩
    obtain ⟨h₁,h₂⟩:=nativeLogCutoff_deriv_support5 a N _ ht
    simp [nativeWeightedRemainderShell4,hs,nativeWeightedRemainder4,nativeLimitCutoffRate4,nativeLimitCutoffRateDerivative4,h₁,h₂]
  · simp [nativeWeightedRemainderShell4,hs]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

