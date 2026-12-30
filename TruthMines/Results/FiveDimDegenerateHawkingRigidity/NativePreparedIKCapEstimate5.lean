/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKCapNorm5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CappedBundleArithmetic5

@[expose] public noncomputable section

open Filter Finset Function Matrix MeasureTheory Set
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma preparedCap_measurable5 (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (r : ℝ) :
    MeasurableSet (nativeBundleCapRegion5 S g r) := by
  have hs := nativeSignedShell_open4 S
  have hr : ContinuousOn (fun X=>|calR4 S g X|) (nativeSignedShell4 S) :=
    ((contDiffOn_calR4 D).continuousOn.mono (fun _ hx=>hx.1)).abs
  have ho := hr.isOpen_inter_preimage hs (isOpen_Ioi (a:=r))
  have he : nativeBundleCapRegion5 S g r = nativeSignedShell4 S \
      (nativeSignedShell4 S ∩ (fun X=>|calR4 S g X|) ⁻¹' Ioi r) := by
    ext X
    change (X∈nativeSignedShell4 S ∧ |calR4 S g X|≤r) ↔
      (X∈nativeSignedShell4 S ∧ ¬(X∈nativeSignedShell4 S ∧ r < |calR4 S g X|))
    constructor
    · rintro ⟨hx,h⟩; exact ⟨hx,fun hh=>not_lt_of_ge h hh.2⟩
    · rintro ⟨hx,h⟩; exact ⟨hx,le_of_not_gt fun hh=>h ⟨hx,hh⟩⟩
  rw [he]
  exact hs.measurableSet.diff ho.measurableSet

private lemma preparedCap_integral_le_full5 {f : Vec4→ℝ}
    (hf : Integrable f) (hn : ∀ X∈nativeSignedShell4 S,0≤f X) (r : ℝ) :
    (∫ X in nativeBundleCapRegion5 S g r,f X)≤∫ X in nativeSignedShell4 S,f X := by
  apply setIntegral_mono_set hf.integrableOn
  · exact (ae_restrict_iff' (nativeSignedShell_open4 S).measurableSet).2 (Eventually.of_forall hn)
  · exact Eventually.of_forall fun _ hx=>hx.1

/-- The full zero-mode estimate for the actual stationary IK tensor and
the exact physical localization. No zero-mean premise is imposed. -/
private lemma preparedCap_mean5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    (δ η τ t₀ a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S)
    {C : ℝ} (hC : 0≤C)
    (hRbound : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),∀ k i,
      |frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X))
        (nativeRiemannTensor5 (stationaryChartMetric5 Ω₁ Ω₂ g) (embed4_5 0 X)) k i|≤C) :
    let F := nativePreparedCapTensor5 P δ η τ t₀ a N
    let b := nativePreparedCapB4 P δ η τ t₀ a N
    let cap := nativeBundleCapRegion5 S g (Real.exp 1*η/τ^2)
    (∫ X in cap,τ^2*orbitMeanSq5 F (embed4_5 0 X)*nativeLogDensity4 S X) ≤
      50000*C^2*(∫ X in cap,τ^2*‖b X‖^2*nativeLogDensity4 S X) := by
  intro F b cap
  let G := stationaryChartMetric5 Ω₁ Ω₂ g
  let w := nativePreparedCapWeight4 S g δ η τ t₀ a N ∘ proj4
  let K := nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  let M := ikDeformB5 G (torusLinGen5 Ω₁ Ω₂) P.aux
  have hK := nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)
  have hKS := nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1)
  have hM (i j : Fin 5) : ContDiffOn ℝ ∞ (fun z=>M z i j) S.collarDomain5 := (P.tensors_flat.1 i j).1
  have hΓ := IKFive.contDiffOn_christoffel5 S.isOpen_collarDomain5 P.vacuum.smooth
    (fun x hx=>(P.vacuum.lorentzian x hx).det_neg.ne)
  have hR (i j k l : Fin 5) : ContDiffOn ℝ ∞ (fun z=>riemann5 G z i j k l) S.collarDomain5 := by
    unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (hΓ i l j) k).sub
      (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (hΓ i k j) l)).add
      (ContDiffOn.sum fun m _=>((hΓ i k m).mul (hΓ m l j)).sub ((hΓ i l m).mul (hΓ m k j)))
  obtain ⟨hw,hcut⟩:=nativePreparedCapWeight_regular5 D δ η τ t₀ a N hsmall
  have hQ (i j k l : Fin 5) := (nativeOrbitWeightedLie_smoothOn5 D hw hcut hR Ω₁ Ω₂ i j k l).continuousOn
  have hH (i j k l : Fin 5) := (nativeOrbitWeightedCorrection_smoothOn5 D hw hcut hM hR i j k l).continuousOn
  have hMi (i j : Fin 5) : ContinuousOn (fun X=>nativeOrbitWeighted11_5 S g Ω₁ Ω₂ w M (embed4_5 0 X) i j) K :=
    ((nativeOrbitWeighted11_smoothOn5 D hw hcut hM i j).continuousOn.comp
      (embedSection_smooth : ContDiff ℝ ∞ (embed4_5 0)).continuous.continuousOn
      (fun X hX=>embedSection_maps S (hKS hX).1))
  have hwz (X : Vec4) (hX : X∉K) : w (embed4_5 0 X)=0 := by
    simp only [w,Function.comp_apply,proj4_embed4_5]
    exact nativePreparedCapWeight_zero5 D δ η τ t₀ a N hsmall hX
  have hR' (X : Vec4) (hx : X∈K∩cap) (i j k l : Fin 5) :
      |nativeFrame13At5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X))
        (riemann5 G) (embed4_5 0 X) i j k l|≤C := hRbound X hx.1 i ![j,k,l]
  have h := nativeOrbitModified_mean_integral_le5 D w
    (fun a b x hx=>nativePreparedCapWeight_rotation5 δ η τ t₀ _ N a b hx)
    Ω₁ Ω₂ M (fun i j k l=>(hR i j k l).of_le (by simp)) hQ hH hK hKS
    (nativePreparedCapBand_rotation5 a N hsmall) hwz hMi (Real.exp 1*η/τ^2) τ hC hR'
  change (∫ X in cap,τ^2*orbitMeanSq5 F (embed4_5 0 X)*nativeLogDensity4 S X) ≤
    50000*C^2*(∫ X in cap,τ^2*orbitEndomorphSq5 (nativePreparedCapDeform5 P δ η τ t₀ a N)
      (embed4_5 0 X)*nativeLogDensity4 S X) at h
  simp_rw [orbitEndomorphSq_pack_norm5,nativePreparedCapB_pack5] at h
  exact h

/-- Pointwise arithmetic admissibility is promoted to a genuine
integrated cap estimate for the prepared stationary IK fields. -/
theorem nativePreparedIK_cap_integrated5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    {δ η τ : ℝ} (hδ : 0≤δ) (hη : 0<η) (hτ : 0<τ)
    (t₀ a : ℝ) (N : ℕ)
    (hsmall : ∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1) → X∈compactNativeShell S)
    (hlam : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),1≤nativeCappedRate4 S g δ η τ X)
    {C K₀ ε₀ : ℝ} (hC : 0≤C) (hK₀ : 0<K₀) (hε₀ : 0<ε₀)
    (hRbound : ∀ X∈nativeLimitBand5 S g (-(N:ℝ)) (a+1),∀ k i,
      |frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X))
        (nativeRiemannTensor5 (stationaryChartMetric5 Ω₁ Ω₂ g) (embed4_5 0 X)) k i|≤C)
    (hNorm : ∀ (F : Tensor13Field5),
      (∀ i j k l,ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5) →
      ∀ X∈nativeSignedShell4 S,∀ lam≥1,
      let u := fun Y=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 Y))
      (1/(calR4 S g X)^2)*orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 Ω₁ Ω₂) F) (embed4_5 0 X) +
        orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 1 0) F) (embed4_5 0 X) +
        orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 0 1) F) (embed4_5 0 X) ≤
          K₀*(nativeCapJetSq5 S g Ω₁ Ω₂ u X+lam^2*‖u X‖^2))
    (hcap : ∀ X∈nativeBundleCapRegion5 S g (Real.exp 1*η/τ^2),∀ m₁ m₂ : ℤ,
      (m₁≠0∨m₂≠0) →
      τ^2≤ε₀*((((m₁:ℝ)*Ω₁+(m₂:ℝ)*Ω₂)/calR4 S g X)^2+
        ((m₁:ℝ)^2+(m₂:ℝ)^2))) :
    let v := nativePreparedCapW4 P δ η τ t₀ a N
    let b := nativePreparedCapB4 P δ η τ t₀ a N
    let μ := nativeLogDensity4 S
    (∫ X in nativeBundleCapRegion5 S g (Real.exp 1*η/τ^2),nativeCapMassSq5 S g δ η τ v X*μ X) ≤
      (ε₀*K₀)*((∫ X in nativeSignedShell4 S,nativeCapJetSq5 S g Ω₁ Ω₂ v X*μ X)+
        (∫ X in nativeSignedShell4 S,nativeCapMassSq5 S g δ η τ v X*μ X))+
      (50000*C^2*(Real.exp δ)^2)*(∫ X in nativeSignedShell4 S,nativeCapMassSq5 S g δ η τ b X*μ X) := by
  intro v b μ
  let K := nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  let cap := nativeBundleCapRegion5 S g (Real.exp 1*η/τ^2)
  let ρ := calR4 S g
  let lam := nativeCappedRate4 S g δ η τ
  let F := nativePreparedCapTensor5 P δ η τ t₀ a N
  let L (p q : ℝ) := lieDeriv13_5 (torusLinGen5 p q) F
  let LE (p q : ℝ) (X : Vec4) := orbitTensorSq5 (L p q) (embed4_5 0 X)
  let d (X : Vec4) := ε₀*((1/(ρ X)^2)*LE Ω₁ Ω₂ X+(LE 1 0 X+LE 0 1 X))*μ X
  let j (X : Vec4) := nativeCapJetSq5 S g Ω₁ Ω₂ v X*μ X
  let q (X : Vec4) := nativeCapMassSq5 S g δ η τ v X*μ X
  let m (X : Vec4) := nativeCapMassSq5 S g δ η τ b X*μ X
  let qτ (X : Vec4) := τ^2*‖v X‖^2*μ X
  let mτ (X : Vec4) := τ^2*‖b X‖^2*μ X
  have hK := nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)
  have hKS := nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1)
  have hcapM := preparedCap_measurable5 D (Real.exp 1*η/τ^2)
  have hF (i j k l : Fin 5) : ContDiffOn ℝ (1:ℕ∞) (fun z=>F z i j k l) S.collarDomain5 :=
    (nativePreparedCapTensor_smooth5 D P δ η τ t₀ a N hsmall i j k l).of_le (by simp)
  have hzeroF (X : Vec4) (hx : X∉K) (i j k l : Fin 5) :
      F (embed4_5 0 X) i j k l=0 :=
    nativePreparedCapTensor_zero5 D P δ η τ t₀ a N hsmall (by rwa [proj4_embed4_5]) i j k l
  have hzeroL (X : Vec4) (hx : X∉K) (p q : ℝ) (i j k l : Fin 5) :
      L p q (embed4_5 0 X) i j k l=0 :=
    nativePreparedCapTensor_lie_zero5 D P δ η τ t₀ a N hsmall (by rwa [proj4_embed4_5]) p q i j k l
  have hvEq : (fun X=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 X)))=v :=
    funext (nativePreparedCapW_pack5 P δ η τ t₀ a N)
  have hzeroV (X : Vec4) (hx : X∉K) : v X=0 := by
    simp [v,nativePreparedCapW4,nativePreparedCapWeight_zero5 D δ η τ t₀ a N hsmall hx]
  have hzeroB (X : Vec4) (hx : X∉K) : b X=0 := by
    simp [b,nativePreparedCapB4,nativePreparedCapWeight_zero5 D δ η τ t₀ a N hsmall hx]
  have hw : ContDiffOn ℝ 2 (nativePreparedCapWeight4 S g δ η τ t₀ a N) (nativeSignedShell4 S) :=
    (nativeCappedAmplitude_contDiff_two4 D δ η τ t₀).mul
      (((nativeLimitCutoff4_smooth_compact5 D a N hsmall).1.of_le (by simp)).contDiffOn)
  have hv : ContDiffOn ℝ 1 v (nativeSignedShell4 S) :=
    (hw.of_le (by simp)).smul ((nativePreparedWFrame_smooth4 D P).of_le (by simp))
  have hb : ContinuousOn b K :=
    (hw.continuousOn.smul (nativePreparedYFrame_smooth4 D P .B).continuousOn).mono hKS
  have hμ : ContinuousOn μ K := (nativeLogDensity_smooth4 S).continuousOn.mono hKS
  have hjInt := nativeCapJet_integrable5 D hK hKS hv hzeroV
  have hqInt := nativeCapMass_integrable5 D δ η τ hK hKS (hv.continuousOn.mono hKS) hzeroV
  have hmInt := nativeCapMass_integrable5 D δ η τ hK hKS hb hzeroB
  have hqτInt : Integrable qτ :=
    nativeCap_compact_integrable5 hK ((continuousOn_const.mul ((hv.continuousOn.mono hKS).norm.pow 2)).mul hμ)
      (fun X hx=>by simp [qτ,hzeroV X hx])
  have hmτInt : Integrable mτ :=
    nativeCap_compact_integrable5 hK ((continuousOn_const.mul (hb.norm.pow 2)).mul hμ)
      (fun X hx=>by simp [mτ,hzeroB X hx])
  have hLE (p q : ℝ) : ContinuousOn (LE p q) K := by
    unfold LE orbitTensorSq5
    apply continuousOn_finsetSum
    intro i _
    exact (((lieDeriv13_continuous5 S.isOpen_collarDomain5 hF
      (contDiff_torusLinGen5 p q).contDiffOn _ _ _ _).comp
      (embedSection_smooth : ContDiff ℝ ∞ (embed4_5 0)).continuous.continuousOn
      (fun X hx=>embedSection_maps S (hKS hx).1)).pow 2)
  have hζ : ContinuousOn (fun X=>1/(ρ X)^2) K := by
    apply continuousOn_const.div (((contDiffOn_calR4 D).continuousOn.mono (fun X hx=>(hKS hx).1)).pow 2)
    intro X hx
    exact pow_ne_zero _ (div_ne_zero (hKS hx).2 (collingFactor4_pos S g X).ne')
  have hdInt : Integrable d := nativeCap_compact_integrable5 hK
    ((continuousOn_const.mul ((hζ.mul (hLE Ω₁ Ω₂)).add ((hLE 1 0).add (hLE 0 1)))).mul hμ)
    (fun X hx=>by simp [d,LE,orbitTensorSq5,hzeroL X hx])
  have hqτ : (∫ X in cap,q X)≤∫ X in cap,qτ X := by
    apply setIntegral_mono_on hqInt.integrableOn hqτInt.integrableOn hcapM
    intro X hx
    have h := pow_le_pow_left₀ (cappedLambda5_pos hτ δ η (nativeCalibratedLog4 S g X)).le
      (cappedLambda_upper5 hδ hτ (nativeCalibratedLog4 S g X)) 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg ‖v X‖))
      (nativeLogDensity_pos4 S hx.1).le
  have hmode := nativeBundleOrbitCap5 D hF hK hKS (nativePreparedCapBand_rotation5 a N hsmall)
    (Ω₁:=Ω₁) (Ω₂:=Ω₂) (ε:=ε₀) (c:=1) (τ:=τ) (ρcap:=Real.exp 1*η/τ^2)
    (fun X hx i j k l=>⟨hzeroF X hx i j k l,hzeroL X hx 1 0 i j k l,hzeroL X hx 0 1 i j k l⟩)
    (fun X hx m₁ m₂ hn=>by simpa only [one_mul] using hcap X hx m₁ m₂ hn)
  simp only [one_mul] at hmode
  change (∫ X in cap,τ^2*orbitTensorSq5 F (embed4_5 0 X)*μ X)≤(∫ X in cap,d X)+
    (∫ X in cap,τ^2*orbitMeanSq5 F (embed4_5 0 X)*μ X) at hmode
  have heq : (fun X=>τ^2*orbitTensorSq5 F (embed4_5 0 X)*μ X)=qτ := by
    funext X
    rw [orbitTensorSq_pack_norm5 F,show packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 X))=v X
      from congrFun hvEq X]
  rw [heq] at hmode
  have hmean := preparedCap_mean5 D P δ η τ t₀ a N hsmall hC hRbound
  have hdle : (∫ X in cap,d X)≤(ε₀*K₀)*((∫ X in nativeSignedShell4 S,j X)+
      (∫ X in nativeSignedShell4 S,q X)) := by
    have hrInt : Integrable (fun X=>(ε₀*K₀)*(j X+q X)) := (hjInt.add hqInt).const_mul _
    have hp : (∫ X in cap,d X)≤∫ X in cap,(ε₀*K₀)*(j X+q X) := by
      apply setIntegral_mono_on hdInt.integrableOn hrInt.integrableOn hcapM
      intro X hx
      by_cases hX : X∈K
      · have he := hNorm F hF X hx.1 (lam X) (hlam X hX)
        change (1/(ρ X)^2)*LE Ω₁ Ω₂ X+LE 1 0 X+LE 0 1 X≤
          K₀*(nativeCapJetSq5 S g Ω₁ Ω₂ (fun Y=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 Y))) X+
            (lam X)^2*‖(fun Y=>packNativeTensor5 (ikTensorField13_5 F (embed4_5 0 Y))) X‖^2) at he
        rw [hvEq] at he
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hε₀.le)
          (nativeLogDensity_pos4 S hx.1).le
        unfold d j q nativeCapMassSq5
        change ε₀*((1/(ρ X)^2)*LE Ω₁ Ω₂ X+(LE 1 0 X+LE 0 1 X))*μ X≤
          ε₀*K₀*(nativeCapJetSq5 S g Ω₁ Ω₂ v X*μ X+(lam X)^2*‖v X‖^2*μ X)
        rw [←add_assoc,←add_mul]
        simpa only [mul_assoc] using hh
      · have hdz : d X=0 := by simp [d,LE,orbitTensorSq5,hzeroL X hX]
        rw [hdz]
        exact mul_nonneg (mul_nonneg hε₀.le hK₀.le) (add_nonneg
          (mul_nonneg (nativeCapJetSq_nonneg5 v X) (nativeLogDensity_pos4 S hx.1).le)
          (mul_nonneg (nativeCapMassSq_nonneg5 δ η τ v X) (nativeLogDensity_pos4 S hx.1).le))
    refine hp.trans ?_
    rw [integral_const_mul,integral_add hjInt.integrableOn hqInt.integrableOn]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (preparedCap_integral_le_full5 hjInt (fun X hx=>mul_nonneg (nativeCapJetSq_nonneg5 v X)
        (nativeLogDensity_pos4 S hx).le) _)
      (preparedCap_integral_le_full5 hqInt (fun X hx=>mul_nonneg (nativeCapMassSq_nonneg5 δ η τ v X)
        (nativeLogDensity_pos4 S hx).le) _)) (mul_nonneg hε₀.le hK₀.le)
  have hmle : (∫ X in cap,mτ X)≤(Real.exp δ)^2*(∫ X in nativeSignedShell4 S,m X) := by
    have hp : (∫ X in cap,mτ X)≤∫ X in cap,(Real.exp δ)^2*m X := by
      apply setIntegral_mono_on hmτInt.integrableOn (hmInt.const_mul _).integrableOn hcapM
      intro X hx
      have hρ : ρ X≠0 := div_ne_zero hx.1.2 (collingFactor4_pos S g X).ne'
      have hl := cappedLambda_cap_radius_lower5 hδ hη hτ hρ hx.2
      change τ*Real.exp (-δ)≤lam X at hl
      have hm' := mul_le_mul_of_nonneg_left hl (Real.exp_pos δ).le
      have hτlam : τ≤Real.exp δ*lam X := by
        have he : Real.exp δ*(τ*Real.exp (-δ))=τ := by
          rw [mul_comm (Real.exp δ),mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
        rwa [he] at hm'
      have hs := pow_le_pow_left₀ hτ.le hτlam 2
      rw [mul_pow] at hs
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖b X‖))
        (nativeLogDensity_pos4 S hx.1).le
      change τ^2*‖b X‖^2*μ X≤(Real.exp δ)^2*((lam X)^2*‖b X‖^2*μ X)
      simpa only [mul_assoc] using h
    refine hp.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (preparedCap_integral_le_full5 hmInt
      (fun X hx=>mul_nonneg (nativeCapMassSq_nonneg5 δ η τ b X) (nativeLogDensity_pos4 S hx).le) _)
      (sq_nonneg _)
  have hmean' : (∫ X in cap,τ^2*orbitMeanSq5 F (embed4_5 0 X)*μ X)≤
      50000*C^2*(∫ X in cap,mτ X) := hmean
  calc
    (∫ X in cap,q X)≤∫ X in cap,qτ X := hqτ
    _≤(∫ X in cap,d X)+(∫ X in cap,τ^2*orbitMeanSq5 F (embed4_5 0 X)*μ X) := hmode
    _≤_ := add_le_add hdle (hmean'.trans (by
      have hmScaled := mul_le_mul_of_nonneg_left hmle (show 0≤50000*C^2 by positivity)
      simpa only [mul_assoc] using hmScaled))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
