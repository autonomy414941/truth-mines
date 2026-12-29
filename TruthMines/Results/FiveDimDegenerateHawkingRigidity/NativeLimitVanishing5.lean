/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLimitInnerDecay5

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Localized energy using the real inner and outer cutoffs. -/
def nativeLimitCutoffEnergy5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (δ η τ t₀ a : ℝ) (N : ℕ) (F : Vec4→ℝ) : Vec4→ℝ :=
  nativeLimitWeighted5 S g δ η τ t₀
    (fun X=>nativeLogCutoff5 a N (nativeCalibratedLog4 S g X)^2*F X)

/-- The estimate to be supplied by the physical wave-transport
Carleman argument. This definition does not assume its conclusion:
both error annuli are retained for every finite cutoff. -/
def NativeLimitCarlemanEstimate5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (δ η τ t₀ a C : ℝ) (F G : Vec4→ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop,
    (∫ X in nativeLimitBand5 S g (-(N:ℝ)) (a+1),
      nativeLimitCutoffEnergy5 S g δ η τ t₀ a N F X) ≤
    C*((∫ X in nativeLimitBand5 S g (-(N:ℝ)) (1-(N:ℝ)),
      nativeLimitWeighted5 S g δ η τ t₀ G X) +
      (∫ X in nativeLimitBand5 S g a (a+1),
      nativeLimitWeighted5 S g δ η τ t₀ G X))

/-- A fixed compact test band strictly inside the outer cutoff has
no residual inner-cutoff error. This is an actual limit of the
weighted native energy inequality with fixed Carleman parameter. -/
theorem nativeLimit_testBand_inequality5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {δ η τ t₀ a C : ℝ} (hδ : 0≤δ) (hτ : 0<τ) (hC : 0≤C)
    {F G : Vec4→ℝ}
    (hFc : ContinuousOn F (nativeSignedShell4 S)) (hGc : ContinuousOn G (nativeSignedShell4 S))
    (hF : ∀ X∈nativeSignedShell4 S,0≤F X) (hG : ∀ X∈nativeSignedShell4 S,0≤G X)
    (hflat : NativeLimitFlatEnergy5 S G)
    (hest : NativeLimitCarlemanEstimate5 S g δ η τ t₀ a C F G)
    {lo hi : ℝ} (hhi : hi<a) :
    Real.exp (2*cappedPhase5 δ η τ t₀ hi) *
      (∫ X in nativeLimitBand5 S g lo hi,F X*nativeLogDensity4 S X) ≤
    C*Real.exp (2*cappedPhase5 δ η τ t₀ a) *
      (∫ X in nativeLimitBand5 S g a (a+1),G X*nativeLogDensity4 S X) := by
  let J := nativeLimitBand5 S g lo hi
  let O := nativeLimitBand5 S g a (a+1)
  let I (N : ℕ) := nativeLimitBand5 S g (-(N:ℝ)) (1-(N:ℝ))
  let L (N : ℕ) := nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  let μ := nativeLogDensity4 S
  let φ := cappedPhase5 δ η τ t₀
  let E (t : ℝ) := Real.exp (2*φ t)
  let f := fun X=>F X*μ X
  let q := fun X=>G X*μ X
  let G' := nativeLimitWeighted5 S g δ η τ t₀ G
  let A := ∫ X in J,f X
  let B := ∫ X in O,q X
  have hJc := nativeLimitBand_compact5 D lo hi
  have hOc := nativeLimitBand_compact5 D a (a+1)
  have hJs := nativeLimitBand_signed5 S g lo hi
  have hOs := nativeLimitBand_signed5 S g a (a+1)
  have hμc := (nativeLogDensity_smooth4 S).continuousOn
  have hfc : ContinuousOn f (nativeSignedShell4 S) := hFc.mul hμc
  have hqc : ContinuousOn q (nativeSignedShell4 S) := hGc.mul hμc
  have hOupper : (∫ X in O,G' X)≤E a*B := by
    unfold B
    rw [←integral_const_mul]
    have hGint := nativeLimitWeighted_band_integrable5 D δ η τ t₀ hGc a (a+1)
    have hqint : IntegrableOn (fun X=>E a*q X) O :=
      (continuousOn_const.mul (hqc.mono hOs)).integrableOn_compact hOc
    apply setIntegral_mono_on hGint hqint hOc.measurableSet
    intro X hx
    have hm := (nativeLimitBand_mem_iff5 S g a (a+1) X).1 hx
    have hE : E (nativeCalibratedLog4 S g X)≤E a :=
      Real.exp_le_exp.mpr (by linarith only [cappedPhase_antitone5 (δ:=δ) (η:=η) (t₀:=t₀) hτ hm.2.2.1])
    change G' X≤E a*(G X*μ X)
    unfold G' nativeLimitWeighted5
    rw [nativeCappedAmplitude_sq5]
    change E (nativeCalibratedLog4 S g X)*G X*μ X≤_
    calc
      _ = E (nativeCalibratedLog4 S g X)*(G X*μ X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hE (mul_nonneg (hG X hm.2.1) (nativeLogDensity_pos4 S hm.2.1).le)
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (1-lo)
  have hlocal : ∀ᶠ N : ℕ in atTop, E hi*A≤
    C*((∫ X in I N,G' X)+E a*B) := by
    filter_upwards [eventually_ge_atTop N₀,hest] with N hN hestN
    have hn : 1-(N:ℝ)≤lo := by
      have h := Nat.cast_le (α:=ℝ).mpr hN
      linarith only [h,hN₀]
    have hJL : J⊆L N := nativeLimitBand_mono5 S g (by linarith) (by linarith)
    let W := nativeLimitCutoffEnergy5 S g δ η τ t₀ a N F
    have hWc : ContinuousOn W (nativeSignedShell4 S) := by
      apply nativeLimitWeighted_continuous5 D
      exact ((((nativeLogCutoff_smooth5 a N).continuous.comp_continuousOn
        (nativeCalibratedLog_smooth4 D).continuousOn).pow 2).mul hFc)
    have hLc := nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)
    have hLs := nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1)
    have hWL : IntegrableOn W (L N) := (hWc.mono hLs).integrableOn_compact hLc
    have hWJ : IntegrableOn W J := hWL.mono_set hJL
    have hJlower : E hi*A≤∫ X in J,W X := by
      unfold A
      rw [←integral_const_mul]
      have hfint : IntegrableOn (fun X=>E hi*f X) J :=
        (continuousOn_const.mul (hfc.mono hJs)).integrableOn_compact hJc
      apply setIntegral_mono_on hfint hWJ hJc.measurableSet
      intro X hx
      have hm := (nativeLimitBand_mem_iff5 S g lo hi X).1 hx
      have hχ : nativeLogCutoff5 a N (nativeCalibratedLog4 S g X)=1 :=
        nativeLogCutoff_one5 (hn.trans hm.2.2.1) (hm.2.2.2.trans hhi.le)
      have hE : E hi≤E (nativeCalibratedLog4 S g X) :=
        Real.exp_le_exp.mpr (by linarith only [cappedPhase_antitone5 (δ:=δ) (η:=η) (t₀:=t₀) hτ hm.2.2.2])
      change E hi*(F X*μ X) ≤ W X
      unfold W nativeLimitCutoffEnergy5 nativeLimitWeighted5
      simp only [hχ,one_pow,one_mul,nativeCappedAmplitude_sq5]
      change E hi*(F X*μ X) ≤ E (nativeCalibratedLog4 S g X)*F X*μ X
      calc
        _ ≤ E (nativeCalibratedLog4 S g X)*(F X*μ X) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg (hF X hm.2.1) (nativeLogDensity_pos4 S hm.2.1).le)
        _ = _ := by ring
    have hWLle : (∫ X in J,W X)≤∫ X in L N,W X := by
      apply setIntegral_mono_set hWL
      · apply (ae_restrict_iff' hLc.measurableSet).2
        exact Eventually.of_forall fun X hx=>nativeLimitWeighted_nonneg5 δ η τ t₀ (hLs hx)
          (mul_nonneg (sq_nonneg _) (hF X (hLs hx)))
      · exact Eventually.of_forall hJL
    have hestN' : (∫ X in L N,W X)≤C*((∫ X in I N,G' X)+(∫ X in O,G' X)) := hestN
    exact hJlower.trans (hWLle.trans (hestN'.trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hOupper) hC)))
  have hliminner := nativeLimitInner_integral_tendsto_zero5 D (η:=η) (t₀:=t₀) hδ hτ hG hGc hflat
  have hlim : Tendsto (fun N : ℕ=>C*((∫ X in I N,G' X)+E a*B)) atTop (𝓝 (C*(E a*B))) := by
    simpa only [zero_add] using (hliminner.add tendsto_const_nhds).const_mul C
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hlocal
  change E hi*A≤C*E a*B
  exact hh.trans_eq (by ring)

/-- No positive native energy survives on a fixed compact inner band
when arbitrarily large admissible Carleman parameters are available.
The phase-gap limit uses the precise sub-half capped rate. -/
theorem nativeLimit_testBand_mass_zero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {δ η t₀ a C : ℝ} (hδ : 0≤δ) (hδ' : δ<1/2) (ha : a≤t₀) (hC : 0≤C)
    {F G : Vec4→ℝ}
    (hFc : ContinuousOn F (nativeSignedShell4 S)) (hGc : ContinuousOn G (nativeSignedShell4 S))
    (hF : ∀ X∈nativeSignedShell4 S,0≤F X) (hG : ∀ X∈nativeSignedShell4 S,0≤G X)
    (hflat : NativeLimitFlatEnergy5 S G)
    (hest : ∀ T : ℝ, ∃ τ≥T, 0<τ ∧ capLogRadius5 η τ≤t₀ ∧
      NativeLimitCarlemanEstimate5 S g δ η τ t₀ a C F G)
    {lo hi : ℝ} (hhi : hi<a) :
    (∫ X in nativeLimitBand5 S g lo hi,F X*nativeLogDensity4 S X)=0 := by
  let J := nativeLimitBand5 S g lo hi
  let O := nativeLimitBand5 S g a (a+1)
  let A := ∫ X in J,F X*nativeLogDensity4 S X
  let B := ∫ X in O,G X*nativeLogDensity4 S X
  have hA : 0≤A := setIntegral_nonneg (nativeLimitBand_compact5 D lo hi).measurableSet
    (fun X hx=>mul_nonneg (hF X (nativeLimitBand_signed5 S g _ _ hx))
      (nativeLogDensity_pos4 S (nativeLimitBand_signed5 S g _ _ hx)).le)
  have hB : 0≤B := setIntegral_nonneg (nativeLimitBand_compact5 D a (a+1)).measurableSet
    (fun X hx=>mul_nonneg (hG X (nativeLimitBand_signed5 S g _ _ hx))
      (nativeLogDensity_pos4 S (nativeLimitBand_signed5 S g _ _ hx)).le)
  let R (τ : ℝ) := τ*Real.exp (-δ*(t₀-capLogRadius5 η τ))
  have hRate : Tendsto R atTop atTop := cappedLambda_min_tendsto5 hδ' t₀
  have hτlimit : Tendsto (fun τ : ℝ=>C*B*Real.exp (-2*(a-hi)*R τ)) atTop (𝓝 0) := by
    have hneg : -2*(a-hi)<0 := by linarith
    have he := Real.tendsto_exp_atBot.comp (hRate.const_mul_atTop_of_neg hneg)
    simpa only [Function.comp_apply,mul_zero] using he.const_mul (C*B)
  by_contra hn
  have hp : 0<A := lt_of_le_of_ne hA (Ne.symm hn)
  have hsmall : ∀ᶠ τ : ℝ in atTop,C*B*Real.exp (-2*(a-hi)*R τ)<A :=
    (tendsto_order.1 hτlimit).2 A hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 hsmall
  obtain ⟨τ,hτT,hτ,hcap,hτest⟩ := hest T
  have hbound := nativeLimit_testBand_inequality5 D hδ hτ hC hFc hGc hF hG hflat hτest (lo:=lo) hhi
  let φ := cappedPhase5 δ η τ t₀
  have hbound' : Real.exp (2*φ hi)*A≤C*Real.exp (2*φ a)*B := hbound
  have hdivide : A≤C*B*Real.exp (2*(φ a-φ hi)) := by
    calc
      A ≤ (C*Real.exp (2*φ a)*B)/Real.exp (2*φ hi) :=
        (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm A _] using hbound')
      _ = _ := by
        rw [show C*Real.exp (2*φ a)*B/Real.exp (2*φ hi)=
          C*B*(Real.exp (2*φ a)/Real.exp (2*φ hi)) by ring,←Real.exp_sub]
        congr 1
        ring
  have hgap := cappedPhase5_difference_lower hδ hτ hcap hhi.le ha
  have hE : Real.exp (2*(φ a-φ hi))≤Real.exp (-2*(a-hi)*R τ) := by
    apply Real.exp_le_exp.mpr
    change (a-hi)*R τ≤φ hi-φ a at hgap
    linarith
  exact (not_lt_of_ge (hdivide.trans (mul_le_mul_of_nonneg_left hE (mul_nonneg hC hB)))) (hT τ hτT)

/-- A nonnegative continuous energy with zero mass on every compact
inner band vanishes pointwise in the open signed interior. -/
theorem nativeLimit_energy_vanishes5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {δ η t₀ a C : ℝ} (hδ : 0≤δ) (hδ' : δ<1/2) (ha : a≤t₀) (hC : 0≤C)
    {F G : Vec4→ℝ}
    (hFc : ContinuousOn F (nativeSignedShell4 S)) (hGc : ContinuousOn G (nativeSignedShell4 S))
    (hF : ∀ X∈nativeSignedShell4 S,0≤F X) (hG : ∀ X∈nativeSignedShell4 S,0≤G X)
    (hflat : NativeLimitFlatEnergy5 S G)
    (hest : ∀ T : ℝ, ∃ τ≥T, 0<τ ∧ capLogRadius5 η τ≤t₀ ∧
      NativeLimitCarlemanEstimate5 S g δ η τ t₀ a C F G)
    {X : Vec4} (hX : X∈smallerNativeShell S) (hSX : X∈nativeSignedShell4 S)
    (ht : nativeCalibratedLog4 S g X<a) : F X=0 := by
  by_contra hne
  have hp : 0<F X := lt_of_le_of_ne (hF X hSX) (Ne.symm hne)
  let t := nativeCalibratedLog4 S g X
  let lo := t-1
  let hi := (t+a)/2
  have hlo : lo<t := by unfold lo; linarith
  have hhi : t<hi := by unfold hi; linarith
  have ha' : hi<a := by unfold hi; linarith
  let J := nativeLimitBand5 S g lo hi
  let f (Y : Vec4) := F Y*nativeLogDensity4 S Y
  have hJc := nativeLimitBand_compact5 D lo hi
  have hJs := nativeLimitBand_signed5 S g lo hi
  have hfc : ContinuousOn f (nativeSignedShell4 S) := hFc.mul (nativeLogDensity_smooth4 S).continuousOn
  have hfpos : 0<f X := mul_pos hp (nativeLogDensity_pos4 S hSX)
  have hKnhds : compactNativeShell S∈𝓝 X :=
    Filter.mem_of_superset ((smallerNativeShell_open S).mem_nhds hX) (smallerNativeShell_subset_compact S)
  have hSn : nativeSignedShell4 S∈𝓝 X := (nativeSignedShell_open4 S).mem_nhds hSX
  have hlogc := (nativeCalibratedLog_smooth4 D).continuousOn.continuousAt hSn
  have hlogn : (fun Y=>nativeCalibratedLog4 S g Y) ⁻¹' Ioo lo hi∈𝓝 X :=
    hlogc.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hlo,hhi⟩)
  have hJn : J∈𝓝 X := by
    refine Filter.mem_of_superset (inter_mem (inter_mem hKnhds hSn) hlogn) ?_
    intro Y hy
    exact (nativeLimitBand_mem_iff5 S g lo hi Y).2 ⟨hy.1.1,hy.1.2,hy.2.1.le,hy.2.2.le⟩
  have hfN : f ⁻¹' Ioi (0:ℝ)∈𝓝 X :=
    (hfc.continuousAt hSn).preimage_mem_nhds (isOpen_Ioi.mem_nhds hfpos)
  have hsupp : Function.support f ∩ J∈𝓝 X :=
    Filter.mem_of_superset (inter_mem hfN hJn) (fun Y hy=>⟨ne_of_gt hy.1,hy.2⟩)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 hsupp
  have hvol : 0<volume (Function.support f ∩ J) :=
    (Metric.measure_ball_pos volume X hr).trans_le (measure_mono hball)
  have hfint : IntegrableOn f J := (hfc.mono hJs).integrableOn_compact hJc
  have hfnonneg : 0≤ᵐ[volume.restrict J] f := by
    apply (ae_restrict_iff' hJc.measurableSet).2
    exact Eventually.of_forall fun Y hy=>mul_nonneg (hF Y (hJs hy)) (nativeLogDensity_pos4 S (hJs hy)).le
  have hpos : 0<∫ Y in J,f Y := (setIntegral_pos_iff_support_of_nonneg_ae hfnonneg hfint).2 hvol
  have hzero := nativeLimit_testBand_mass_zero5 D hδ hδ' ha hC hFc hGc hF hG hflat hest (lo:=lo) ha'
  exact hpos.ne' hzero

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
