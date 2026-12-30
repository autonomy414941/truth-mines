/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleOrbitBoost5

@[expose] public noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive UnadaptedReslicing

/-- The localized mixed tensor and deformation in the true calibrated frame. -/
def nativeOrbitWeighted13_5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (w : Vec5 → ℝ) (F : Tensor13Field5) : Tensor13Field5 :=
  fun z i j k l => w z * nativeFrame13At5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) F z i j k l

def nativeOrbitWeighted11_5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (w : Vec5 → ℝ) (M : Vec5 → Fin 5 → Fin 5 → ℝ) : Vec5 → Fin 5 → Fin 5 → ℝ :=
  fun z i j => w z * frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z)
    (fun p (q : Fin 1 → Fin 5) => M z p (q 0)) i ![j]

lemma nativeOrbitWeighted13_add5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (w : Vec5 → ℝ) (F H : Tensor13Field5) :
    nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w (fun z i j k l => F z i j k l + H z i j k l) =
      fun z i j k l => nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w F z i j k l +
        nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w H z i j k l := by
  funext z i j k l
  unfold nativeOrbitWeighted13_5 nativeFrame13At5
  change w z * frameTensor _ (fun p q => ikTensorField13_5 F z p q +
    ikTensorField13_5 H z p q) i ![j,k,l] = _
  rw [frameTensor_add5,mul_add]

/-- The componentwise orbit mean of the genuine, localized modified
curvature is precisely that of the deformation correction. -/
theorem nativeOrbitModified_mean_eq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (w : Vec5 → ℝ)
    (hw : ∀ a b z, z ∈ S.collarDomain5 → w (rotT2_5 a b z) = w z)
    (c d : ℝ) {R : Tensor13Field5} (M : Vec5 → Fin 5 → Fin 5 → ℝ)
    (hR : ∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z => R z i j k l) S.collarDomain5)
    (hQ : ∀ i j k l, ContinuousOn (fun z => nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w
      (lieDeriv13_5 (torusLinGen5 c d) R) z i j k l) S.collarDomain5)
    (hH : ∀ i j k l, ContinuousOn (fun z => nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w
      (endomorphAct13_5 M R) z i j k l) S.collarDomain5)
    {x : Vec5} (hx : x ∈ S.collarDomain5) :
    orbitMeanSq5 (nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w
      (fun z i j k l => lieDeriv13_5 (torusLinGen5 c d) R z i j k l +
        endomorphAct13_5 M R z i j k l)) x =
      orbitMeanSq5 (nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w (endomorphAct13_5 M R)) x := by
  rw [nativeOrbitWeighted13_add5]
  exact orbitMeanSq_add_of_zero5 hQ hH hx
    (nativeFrame_weighted_lie_mean_zero5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂)
      (fun a b x hx=>nativeStationaryBoost_rotation_matrix5 D a b hx) hR w hw c d hx)

/-- The pointwise correction estimate distributes the localization
weight once, on the actual rank-(1,1) deformation. -/
theorem nativeOrbitWeightedCorrection_energy_le5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (w : Vec5→ℝ)
    (M : Vec5 → Fin 5 → Fin 5 → ℝ) (R : Tensor13Field5)
    {x : Vec5} (hx : x ∈ nativeNonzeroCalibratedDomain5 S g)
    {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ i j k l, |nativeFrame13At5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x) R x i j k l| ≤ C) :
    orbitTensorSq5 (nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w (endomorphAct13_5 M R)) x ≤
      50000*C^2*orbitEndomorphSq5 (nativeOrbitWeighted11_5 S g Ω₁ Ω₂ w M) x := by
  exact nativeFrame_weightedCorrection_energy_le5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂)
    w M R x (nativeStationaryBoost_det_ne5 D hx) hC hR

private lemma cap_measurable_orbit5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (ρcap : ℝ) : MeasurableSet (nativeBundleCapRegion5 S g ρcap) := by
  have hr : ContinuousOn (fun X => |calR4 S g X|) (nativeSignedShell4 S) :=
    ((contDiffOn_calR4 D).continuousOn.mono (fun _ hx=>hx.1)).abs
  have ho := hr.isOpen_inter_preimage (nativeSignedShell_open4 S) (isOpen_Ioi (a := ρcap))
  have he : nativeBundleCapRegion5 S g ρcap = nativeSignedShell4 S \
      (nativeSignedShell4 S ∩ (fun X => |calR4 S g X|) ⁻¹' Ioi ρcap) := by
    ext X
    change (X∈nativeSignedShell4 S ∧ |calR4 S g X| ≤ ρcap) ↔
      (X∈nativeSignedShell4 S ∧ ¬(X∈nativeSignedShell4 S ∧ ρcap < |calR4 S g X|))
    constructor
    · rintro ⟨hx,hρ⟩
      exact ⟨hx,fun h=>not_lt_of_ge hρ h.2⟩
    · rintro ⟨hx,hρ⟩
      exact ⟨hx,le_of_not_gt fun h=>hρ ⟨hx,h⟩⟩
  rw [he]
  exact (nativeSignedShell_open4 S).measurableSet.diff ho.measurableSet

private lemma integrable_of_compact_zero5 {K : Set Vec4} {f : Vec4→ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hz : ∀ X ∉ K, f X=0) :
    Integrable f := by
  have he : K.indicator f = f := by
    funext X
    by_cases hX : X∈K
    · simp [hX]
    · simp [hX,hz X hX]
  rw [←he,integrable_indicator_iff hK.measurableSet]
  exact hf.integrableOn_compact hK

/-- Integrated absorption of the retained zero mode, in the exact native
log-density and on the true radial cap. The sole right-hand term is the
localized deformation energy, not a separately postulated zero mode. -/
theorem nativeOrbitModified_mean_integral_le5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (w : Vec5→ℝ) (hw : ∀ a b z, z∈S.collarDomain5 → w (rotT2_5 a b z)=w z)
    (c d : ℝ) {R : Tensor13Field5} (M : Vec5→Fin 5→Fin 5→ℝ)
    (hR : ∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z=>R z i j k l) S.collarDomain5)
    (hQ : ∀ i j k l, ContinuousOn (fun z=>nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w
      (lieDeriv13_5 (torusLinGen5 c d) R) z i j k l) S.collarDomain5)
    (hH : ∀ i j k l, ContinuousOn (fun z=>nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w
      (endomorphAct13_5 M R) z i j k l) S.collarDomain5)
    {K : Set Vec4} (hK : IsCompact K) (hKS : K ⊆ nativeSignedShell4 S)
    (hInv : ∀ a b X, X∈K → rotT2_4 a b X∈K)
    (hzero : ∀ X∉K, w (embed4_5 0 X)=0)
    (hM : ∀ i j, ContinuousOn (fun X=>nativeOrbitWeighted11_5 S g Ω₁ Ω₂ w M (embed4_5 0 X) i j) K)
    (ρcap τ : ℝ) {C : ℝ} (hC : 0≤C)
    (hRC : ∀ X∈K ∩ nativeBundleCapRegion5 S g ρcap, ∀ i j k l,
      |nativeFrame13At5 (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X)) R (embed4_5 0 X) i j k l|≤C) :
    let W := nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w (fun z i j k l =>
      lieDeriv13_5 (torusLinGen5 c d) R z i j k l + endomorphAct13_5 M R z i j k l)
    (∫ X in nativeBundleCapRegion5 S g ρcap,
      τ^2 * orbitMeanSq5 W (embed4_5 0 X) * nativeLogDensity4 S X) ≤
      50000*C^2 * (∫ X in nativeBundleCapRegion5 S g ρcap,
      τ^2 * orbitEndomorphSq5 (nativeOrbitWeighted11_5 S g Ω₁ Ω₂ w M) (embed4_5 0 X) *
        nativeLogDensity4 S X) := by
  intro W
  let E := nativeBundleCapRegion5 S g ρcap
  let H := nativeOrbitWeighted13_5 S g Ω₁ Ω₂ w (endomorphAct13_5 M R)
  let B := nativeOrbitWeighted11_5 S g Ω₁ Ω₂ w M
  let μ := nativeLogDensity4 S
  have hE : MeasurableSet E := cap_measurable_orbit5 D ρcap
  have hzH (X : Vec4) (hX : X∉K) (i j k l : Fin 5) : H (embed4_5 0 X) i j k l = 0 := by
    simp [H,nativeOrbitWeighted13_5,hzero X hX]
  have hfirst := nativeOrbitMean_integral_le5 D hH hK hKS hInv hzH ρcap τ
  have he : (∫ X in E, τ^2 * orbitMeanSq5 W (embed4_5 0 X) * μ X) =
      ∫ X in E, τ^2 * orbitMeanSq5 H (embed4_5 0 X) * μ X := by
    apply setIntegral_congr_fun hE
    intro X hX
    change X∈nativeBundleCapRegion5 S g ρcap at hX
    change τ^2*orbitMeanSq5 W (embed4_5 0 X)*μ X=
      τ^2*orbitMeanSq5 H (embed4_5 0 X)*μ X
    have he' : orbitMeanSq5 W (embed4_5 0 X)=orbitMeanSq5 H (embed4_5 0 X) :=
      nativeOrbitModified_mean_eq5 D w hw c d M hR hQ hH (embedSection_maps S hX.1.1)
    rw [he']
  rw [he]
  refine hfirst.trans ?_
  rw [←integral_const_mul]
  let f (X : Vec4) := τ^2 * orbitTensorSq5 H (embed4_5 0 X)*μ X
  let q (X : Vec4) := 50000*C^2*(τ^2*orbitEndomorphSq5 B (embed4_5 0 X)*μ X)
  change (∫ X in E, f X) ≤ ∫ X in E, q X
  have hμ : ContinuousOn μ K := (nativeLogDensity_smooth4 S).continuousOn.mono hKS
  have hf0 : ContinuousOn (fun X=>orbitTensorSq5 H (embed4_5 0 X)) K := by
    unfold orbitTensorSq5
    exact continuousOn_finsetSum _ fun p _ => ((hH _ _ _ _).comp ((embedSection_smooth : ContDiff ℝ ∞ (embed4_5 0)).continuous.continuousOn)
      (fun X hX=>embedSection_maps S (hKS hX).1)).pow 2
  have hq0 : ContinuousOn (fun X=>orbitEndomorphSq5 B (embed4_5 0 X)) K := by
    unfold orbitEndomorphSq5
    exact continuousOn_finsetSum _ fun i _=>continuousOn_finsetSum _ fun j _=>(hM i j).pow 2
  have hf : ContinuousOn f K := (continuousOn_const.mul hf0).mul hμ
  have hq : ContinuousOn q K := continuousOn_const.mul ((continuousOn_const.mul hq0).mul hμ)
  have hfz (X : Vec4) (hX : X∉K) : f X=0 := by simp [f,orbitTensorSq5,hzH X hX]
  have hqz (X : Vec4) (hX : X∉K) : q X=0 := by simp [q,B,orbitEndomorphSq5,nativeOrbitWeighted11_5,hzero X hX]
  apply setIntegral_mono_on (integrable_of_compact_zero5 hK hf hfz).integrableOn
    (integrable_of_compact_zero5 hK hq hqz).integrableOn hE
  intro X hX
  by_cases hXK : X∈K
  · have hX' : embed4_5 0 X∈nativeNonzeroCalibratedDomain5 S g := by
      refine ⟨embedSection_maps S (hKS hXK).1,?_⟩
      unfold calR5 calR4
      rw [proj4_embed4_5]
      exact div_ne_zero (hKS hXK).2 (collingFactor4_pos S g X).ne'
    have hh := nativeOrbitWeightedCorrection_energy_le5 D w M R hX' hC (hRC X ⟨hXK,hX⟩)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg τ))
      (nativeLogDensity_pos4 S (hKS hXK)).le
    change τ^2*orbitTensorSq5 H (embed4_5 0 X)*μ X≤
      50000*C^2*(τ^2*orbitEndomorphSq5 B (embed4_5 0 X)*μ X)
    change τ^2*orbitTensorSq5 H (embed4_5 0 X)*μ X≤
      τ^2*(50000*C^2*orbitEndomorphSq5 B (embed4_5 0 X))*μ X at hm
    exact hm.trans (le_of_eq (by ring))
  · rw [hfz X hXK,hqz X hXK]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
