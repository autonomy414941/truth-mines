/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleOrbitMean5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceCovector5

@[expose] public noncomputable section

open Filter Finset Function Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open IKFive UnadaptedReslicing

private def rotIso4 (a b : ℝ) : Vec4 ≃ₗᵢ[ℝ] Vec4 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (rotationCLM a b).toLinearMap
      norm_map' := fun X => by
        change ‖rotationCLM a b X‖ = ‖X‖
        rw [rotationCLM_apply]
        have h := rotT2_4_inner a b X X
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
    (fun X => ⟨rotT2_4 (-a) (-b) X, by
      change rotationCLM a b (rotT2_4 (-a) (-b) X) = X
      rw [rotationCLM_apply, ←rotT2_4_add, add_neg_cancel, add_neg_cancel, rotT2_4_zero]⟩)

private lemma rotIso4_apply (a b : ℝ) (X : Vec4) :
    rotIso4 a b X = rotT2_4 a b X :=
  rotationCLM_apply a b X

private lemma nativeRotation_preservingOn4 {K : Set Vec4} (hK : MeasurableSet K)
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K) (a b : ℝ) :
    MeasurePreserving (rotIso4 a b) (volume.restrict K) (volume.restrict K) := by
  let e := rotIso4 a b
  have hm := e.measurePreserving
  have hpre : e ⁻¹' K = K := by
    ext X
    constructor
    · intro h
      have h' : rotT2_4 a b X ∈ K := by
        change e X ∈ K at h
        simpa only [e, rotIso4_apply] using h
      have hi := hInv (-a) (-b) _ h'
      rwa [←rotT2_4_add, neg_add_cancel, neg_add_cancel, rotT2_4_zero] at hi
    · intro h
      change rotIso4 a b X ∈ K
      rw [rotIso4_apply]
      exact hInv a b X h
  refine ⟨hm.measurable, ?_⟩
  ext B hB
  calc
    _ = volume (e ⁻¹' B ∩ K) := by
      rw [Measure.map_apply hm.measurable hB, Measure.restrict_apply (hm.measurable hB)]
    _ = volume (e ⁻¹' (B ∩ K)) := by rw [Set.preimage_inter, hpre]
    _ = volume (B ∩ K) := by rw [←Measure.map_apply hm.measurable (hB.inter hK), hm.map_eq]
    _ = _ := (Measure.restrict_apply hB).symm

private lemma rot_integralOn_eq4 {K : Set Vec4} (hK : MeasurableSet K)
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K) (a b : ℝ) (f : Vec4 → ℝ) :
    (∫ X in K, f (rotT2_4 a b X)) = ∫ X in K, f X := by
  let e := rotIso4 a b
  have h := (nativeRotation_preservingOn4 hK hInv a b).integral_comp
    e.toHomeomorph.measurableEmbedding f
  simpa only [e, rotIso4_apply] using h

private def angleMeasure5 : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 (2*Real.pi))).prod (volume.restrict (Ioc 0 (2*Real.pi)))

private lemma boxAverage_eq_prod5 {v : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) :
    boxAverage v = ((2*Real.pi)^2)⁻¹ *
      ∫ θ, v θ.1 θ.2 ∂angleMeasure5 := by
  have hi : Integrable (Function.uncurry v) angleMeasure5 := by
    unfold angleMeasure5
    rw [Measure.prod_restrict]
    exact (hv.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold boxAverage
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [show (∫ θ, v θ.1 θ.2 ∂angleMeasure5) =
      ∫ a in Ioc 0 (2*Real.pi), ∫ b in Ioc 0 (2*Real.pi), v a b from
    integral_prod _ hi]

private lemma continuous_boxAverage5 {A : Type*} [TopologicalSpace A]
    {v : A → ℝ → ℝ → ℝ}
    (hv : Continuous (fun p : (A × ℝ) × ℝ => v p.1.1 p.1.2 p.2)) :
    Continuous (fun X => boxAverage (v X)) := by
  have h1 : Continuous (fun p : A × ℝ =>
      ∫ b in (0:ℝ)..(2*Real.pi), v p.1 p.2 b) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hv _ _
  have h2 : Continuous (fun X : A =>
      ∫ a in (0:ℝ)..(2*Real.pi), ∫ b in (0:ℝ)..(2*Real.pi), v X a b) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) h1 _ _
  exact continuous_const.mul h2

private lemma orbit_comp_joint5 {K : Set Vec4}
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K)
    {f : Vec4 → ℝ} (hf : ContinuousOn f K) :
    Continuous (fun p : (K × ℝ) × ℝ => f (rotT2_4 p.1.2 p.2 p.1.1)) := by
  have hr : Continuous (fun p : (K × ℝ) × ℝ => rotT2_4 p.1.2 p.2 p.1.1) :=
    contDiff_rotT2_4.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))
  exact hf.domRestrict.comp (hr.subtype_mk (fun p => hInv _ _ _ p.1.1.property))

private lemma orbit_comp_continuous5 {K : Set Vec4}
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K)
    {f : Vec4 → ℝ} (hf : ContinuousOn f K) {X : Vec4} (hX : X ∈ K) :
    Continuous (fun θ : ℝ × ℝ => f (rotT2_4 θ.1 θ.2 X)) := by
  let Φ : ℝ × ℝ → (K × ℝ) × ℝ := fun θ => ((⟨X,hX⟩,θ.1), θ.2)
  have hΦ : Continuous Φ := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  exact (orbit_comp_joint5 hInv hf).comp hΦ

private lemma orbit_average_continuousOn5 {K : Set Vec4}
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K)
    {f : Vec4 → ℝ} (hf : ContinuousOn f K) :
    ContinuousOn (fun X => boxAverage (fun a b => f (rotT2_4 a b X))) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_boxAverage5 (orbit_comp_joint5 hInv hf)

/-- Fubini on a genuinely invariant compact set in the ambient Euclidean
space. The angular integration is the normalized Haar box integral. -/
theorem nativeOrbitAverage_integral_eq5 {K : Set Vec4} (hK : IsCompact K)
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K)
    {f : Vec4 → ℝ} (hf : ContinuousOn f K) :
    (∫ X in K, boxAverage (fun a b => f (rotT2_4 a b X))) = ∫ X in K, f X := by
  let _ : SFinite angleMeasure5 := by unfold angleMeasure5; infer_instance
  let H := fun p : Vec4 × (ℝ × ℝ) => f (rotT2_4 p.2.1 p.2.2 p.1)
  have hH : ContinuousOn H (K ×ˢ (univ : Set (ℝ × ℝ))) := by
    exact hf.comp (contDiff_rotT2_4.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst))).continuousOn
      (fun p hp => hInv _ _ _ hp.1)
  have hi : Integrable H ((volume.restrict K).prod angleMeasure5) := by
    unfold angleMeasure5
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact (hH.mono (Set.prod_mono subset_rfl
      (subset_univ (Icc 0 (2*Real.pi) ×ˢ Icc 0 (2*Real.pi))))).integrableOn_compact
      (hK.prod (isCompact_Icc.prod isCompact_Icc)) |>.mono_set
      (Set.prod_mono subset_rfl (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hbox : EqOn (fun X => boxAverage (fun a b => f (rotT2_4 a b X)))
      (fun X => ((2*Real.pi)^2)⁻¹ * ∫ θ, H (X,θ) ∂angleMeasure5) K :=
    fun X hX => boxAverage_eq_prod5 (orbit_comp_continuous5 hInv hf hX)
  rw [setIntegral_congr_fun hK.measurableSet hbox, integral_const_mul,
    integral_integral_swap hi]
  have hconst (θ : ℝ × ℝ) : (∫ X in K, H (X,θ)) = ∫ X in K, f X :=
    rot_integralOn_eq4 hK.measurableSet hInv θ.1 θ.2 f
  simp_rw [hconst]
  have hc : Continuous (Function.uncurry (fun (_ _ : ℝ) => (∫ X in K, f X))) := by
    change Continuous (fun _ : ℝ × ℝ => ∫ X in K, f X)
    exact continuous_const
  rw [←boxAverage_eq_prod5 hc]
  exact boxAverage_const _

private lemma rot_embed4_5 (a b : ℝ) (X : Vec4) :
    rotT2_5 a b (embed4_5 0 X) = embed4_5 0 (rotT2_4 a b X) := by
  simp only [rotT2_5, proj4_embed4_5, embed4_5_zero]

private lemma orbitTensorSq_section_continuousOn5 {S : CompactT2HorizonShell3}
    {G : Tensor13Field5}
    (hG : ∀ i j k l, ContinuousOn (fun z => G z i j k l) S.collarDomain5) :
    ContinuousOn (fun X => orbitTensorSq5 G (embed4_5 0 X)) S.U_shell := by
  unfold orbitTensorSq5
  exact continuousOn_finsetSum _ fun i _ =>
    ((hG i.1 i.2.1 i.2.2.1 i.2.2.2).comp (ContDiff.continuous embedSection_smooth).continuousOn
      (embedSection_maps S)).pow 2

private lemma torusPull_continuous_generic5 {A : Type*} [TopologicalSpace A]
    {a b : A → ℝ} {Y : A → Vec5} {G : Tensor13Field5}
    (ht : ∀ p q r s, Continuous (fun z => G (rotT2_5 (a z) (b z) (Y z)) p q r s))
    (hJ : ∀ p q, Continuous (fun z => rotT2Matrix5 (a z) (b z) p q))
    (i j k l : Fin 5) :
    Continuous (fun z => torusPull13_5 (a z) (b z) G (Y z) i j k l) := by
  unfold torusPull13_5
  exact continuous_finsetSum _ fun p _ =>
    continuous_finsetSum _ fun q _ =>
      continuous_finsetSum _ fun r _ =>
        continuous_finsetSum _ fun s _ =>
          ((((ht p q r s).mul (hJ p i)).mul (hJ q j)).mul (hJ r k)).mul (hJ s l)

private lemma continuous_rotMatrix_joint5 {K : Set Vec4} (p q : Fin 5) :
    Continuous (fun z : (K × ℝ) × ℝ => rotT2Matrix5 z.1.2 z.2 p q) := by
  let A : (K × ℝ) × ℝ → ℝ × ℝ := fun z => (z.1.2,z.2)
  let B : ℝ × ℝ → ℝ := fun θ => rotT2Matrix5 θ.1 θ.2 p q
  have hA : Continuous A := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hB : Continuous B := (contDiff_rotT2Matrix5_entry p q).continuous
  change Continuous (B ∘ A)
  exact hB.comp hA

private lemma continuous_rotated_section_component5 {S : CompactT2HorizonShell3}
    {G : Tensor13Field5} {K : Set Vec4} (hKS : K ⊆ S.U_shell)
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K)
    (p q r s : Fin 5)
    (hG : ContinuousOn (fun z => G z p q r s) S.collarDomain5) :
    Continuous (fun z : (K × ℝ) × ℝ =>
      G (rotT2_5 z.1.2 z.2 (embed4_5 0 z.1.1)) p q r s) := by
  simp_rw [rot_embed4_5]
  have hf : ContinuousOn (fun X => G (embed4_5 0 X) p q r s) K :=
    (hG.comp (ContDiff.continuous embedSection_smooth).continuousOn
      (embedSection_maps S)).mono hKS
  exact orbit_comp_joint5 hInv hf

private lemma torusPull_section_joint5 {S : CompactT2HorizonShell3}
    {G : Tensor13Field5} {K : Set Vec4} (hKS : K ⊆ S.U_shell)
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K)
    (hG : ∀ i j k l, ContinuousOn (fun z => G z i j k l) S.collarDomain5)
    (i j k l : Fin 5) :
    Continuous (fun p : (K × ℝ) × ℝ =>
      torusPull13_5 p.1.2 p.2 G (embed4_5 0 p.1.1) i j k l) :=
  torusPull_continuous_generic5 (a := fun p : (K × ℝ) × ℝ => p.1.2)
    (b := fun p => p.2) (Y := fun p => embed4_5 0 p.1.1) (G := G)
    (fun p q r s => continuous_rotated_section_component5 hKS hInv p q r s (hG p q r s))
    (fun p q => continuous_rotMatrix_joint5 (K := K) p q) i j k l

private lemma orbitMeanSq_section_continuousOn5 {S : CompactT2HorizonShell3}
    {G : Tensor13Field5}
    (hG : ∀ i j k l, ContinuousOn (fun z => G z i j k l) S.collarDomain5) :
    ContinuousOn (fun X => orbitMeanSq5 G (embed4_5 0 X)) S.U_shell := by
  unfold orbitMeanSq5
  apply continuousOn_finsetSum
  intro i _
  have hc : ContinuousOn (fun X => boxAverage (fun a b =>
      torusPull13_5 a b G (embed4_5 0 X) i.1 i.2.1 i.2.2.1 i.2.2.2)) S.U_shell := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_boxAverage5 (torusPull_section_joint5 (K := S.U_shell) subset_rfl
      (fun a b X hX => S.rot_invariant_shell a b hX) hG _ _ _ _)
  exact hc.pow 2

private lemma boxAverage_const_mul5 (c : ℝ) (v : ℝ → ℝ → ℝ) :
    boxAverage (fun a b => c * v a b) = c * boxAverage v := by
  unfold boxAverage
  simp_rw [intervalIntegral.integral_const_mul]
  ring

private lemma boxAverage_add5 {v w : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) (hw : Continuous (Function.uncurry w)) :
    boxAverage (fun a b => v a b + w a b) = boxAverage v + boxAverage w := by
  simpa only [one_mul] using boxAverage_linear5 hv hw 1 1

/-- The signed native shell restricted by the calibrated radial cap. -/
def nativeBundleCapRegion5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (ρcap : ℝ) : Set Vec4 :=
  {X ∈ nativeSignedShell4 S | |calR4 S g X| ≤ ρcap}

private lemma nativeBundleCapRegion_measurable5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {a b : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g a b) (ρcap : ℝ) :
    MeasurableSet (nativeBundleCapRegion5 S g ρcap) := by
  have hs := nativeSignedShell_open4 S
  have hr : ContinuousOn (fun X => |calR4 S g X|) (nativeSignedShell4 S) :=
    ((contDiffOn_calR4 D).continuousOn.mono (fun _ hx => hx.1)).abs
  have ho := hr.isOpen_inter_preimage hs (isOpen_Ioi (a := ρcap))
  have he : nativeBundleCapRegion5 S g ρcap = nativeSignedShell4 S \
      (nativeSignedShell4 S ∩ (fun X => |calR4 S g X|) ⁻¹' Ioi ρcap) := by
    ext X
    change (X ∈ nativeSignedShell4 S ∧ |calR4 S g X| ≤ ρcap) ↔
      (X ∈ nativeSignedShell4 S ∧ ¬(X ∈ nativeSignedShell4 S ∧ ρcap < |calR4 S g X|))
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx,fun hh => not_lt_of_ge h hh.2⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx,le_of_not_gt (fun hlt => h ⟨hx,hlt⟩)⟩
  rw [he]
  exact hs.measurableSet.diff ho.measurableSet

private lemma nativeBundleCapRegion_rotation5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {ρcap : ℝ}
    (a b : ℝ) {X : Vec4} (hX : X ∈ nativeBundleCapRegion5 S g ρcap) :
    rotT2_4 a b X ∈ nativeBundleCapRegion5 S g ρcap := by
  have hr := S.rot_invariant_r a b X hX.1.1
  refine ⟨⟨S.rot_invariant_shell a b hX.1.1, ?_⟩, ?_⟩
  · rw [hr]; exact hX.1.2
  · unfold calR4
    rw [hr, collingFactor4_rotation5 S g a b hX.1.1]
    exact hX.2

private lemma nativeBundleCap_inter_compact5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {a b : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g a b)
    {K : Set Vec4} (hK : IsCompact K) (hKS : K ⊆ nativeSignedShell4 S)
    (ρcap : ℝ) : IsCompact (K ∩ nativeBundleCapRegion5 S g ρcap) := by
  have hρ : ContinuousOn (calR4 S g) K :=
    (contDiffOn_calR4 D).continuousOn.mono (fun X hX => (hKS hX).1)
  have he : K ∩ nativeBundleCapRegion5 S g ρcap =
      K ∩ (fun X => |calR4 S g X|) ⁻¹' Iic ρcap := by
    ext X
    constructor
    · intro hX
      exact ⟨hX.1,hX.2.2⟩
    · intro hX
      exact ⟨hX.1,hKS hX.1,hX.2⟩
  rw [he]
  exact hρ.abs.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hK ρcap

private lemma nativeMean_outside_support5
    {K : Set Vec4} (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K)
    {F : Tensor13Field5}
    (hzero : ∀ X ∉ K, ∀ i j k l, F (embed4_5 0 X) i j k l = 0)
    {X : Vec4} (hX : X ∉ K) : orbitMeanSq5 F (embed4_5 0 X) = 0 := by
  have hr (a b : ℝ) : rotT2_4 a b X ∉ K := by
    intro hY
    apply hX
    have he := hInv (-a) (-b) _ hY
    rwa [←rotT2_4_add, neg_add_cancel, neg_add_cancel, rotT2_4_zero] at he
  have he (a b : ℝ) (i j k l : Fin 5) :
      torusPull13_5 a b F (embed4_5 0 X) i j k l = 0 := by
    unfold torusPull13_5
    rw [rot_embed4_5]
    simp only [hzero _ (hr a b),zero_mul,Finset.sum_const_zero]
  simp [orbitMeanSq5,he,boxAverage_const]

/-- True native bundle cap estimate, with the zero mode retained explicitly.
The compact support can include arbitrary torus orbits in the signed shell;
no scalar coordinate ansatz, zero-mean hypothesis, or ad hoc angular
measure enters the estimate. -/
theorem nativeBundleOrbitCap5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ωa Ωb : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ωa Ωb)
    {F : Tensor13Field5}
    (hF : ∀ i j k l, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => F z i j k l) S.collarDomain5)
    {K : Set Vec4} (hK : IsCompact K) (hKS : K ⊆ nativeSignedShell4 S)
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K)
    {Ω₁ Ω₂ ε c τ ρcap : ℝ}
    (hzero : ∀ X ∉ K, ∀ i j k l,
      F (embed4_5 0 X) i j k l = 0 ∧
      lieDeriv13_5 (torusLinGen5 1 0) F (embed4_5 0 X) i j k l = 0 ∧
      lieDeriv13_5 (torusLinGen5 0 1) F (embed4_5 0 X) i j k l = 0)
    (hcap : ∀ X ∈ nativeBundleCapRegion5 S g ρcap, ∀ m₁ m₂ : ℤ,
      (m₁ ≠ 0 ∨ m₂ ≠ 0) →
      τ^2 ≤ ε * ((((m₁ : ℝ)*Ω₁+(m₂ : ℝ)*Ω₂)/calR4 S g X)^2+
        c*((m₁ : ℝ)^2+(m₂ : ℝ)^2))) :
    (∫ X in nativeBundleCapRegion5 S g ρcap,
      τ^2 * orbitTensorSq5 F (embed4_5 0 X) * nativeLogDensity4 S X) ≤
    (∫ X in nativeBundleCapRegion5 S g ρcap,
      ε * ((1/(calR4 S g X)^2) *
        orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 Ω₁ Ω₂) F) (embed4_5 0 X) +
        c * (orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 1 0) F) (embed4_5 0 X) +
          orbitTensorSq5 (lieDeriv13_5 (torusLinGen5 0 1) F) (embed4_5 0 X))) *
          nativeLogDensity4 S X) +
    (∫ X in nativeBundleCapRegion5 S g ρcap,
      τ^2 * orbitMeanSq5 F (embed4_5 0 X) * nativeLogDensity4 S X) := by
  let C := nativeBundleCapRegion5 S g ρcap
  let J := K ∩ C
  have hJC : J ⊆ C := inter_subset_right
  have hJK : J ⊆ K := inter_subset_left
  have hJS : J ⊆ S.U_shell := fun X hX => (hKS (hJK hX)).1
  have hC : MeasurableSet C := nativeBundleCapRegion_measurable5 D _
  have hρ : ContinuousOn (calR4 S g) K :=
    (contDiffOn_calR4 D).continuousOn.mono (fun X hX => (hKS hX).1)
  have hJ : IsCompact J := nativeBundleCap_inter_compact5 D hK hKS ρcap
  have hJI : ∀ a b X, X ∈ J → rotT2_4 a b X ∈ J :=
    fun a b X hX => ⟨hInv a b X hX.1,nativeBundleCapRegion_rotation5 a b hX.2⟩
  let μ := nativeLogDensity4 S
  let ρ := calR4 S g
  let L (a b : ℝ) := lieDeriv13_5 (torusLinGen5 a b) F
  let E (G : Tensor13Field5) (X : Vec4) := orbitTensorSq5 G (embed4_5 0 X)
  let M (X : Vec4) := orbitMeanSq5 F (embed4_5 0 X)
  let f (X : Vec4) := τ^2 * E F X * μ X
  let d (X : Vec4) := ε * ((1/(ρ X)^2)*E (L Ω₁ Ω₂) X +
      c*(E (L 1 0) X+E (L 0 1) X))*μ X
  let m (X : Vec4) := τ^2*M X*μ X
  change (∫ X in C, f X) ≤ (∫ X in C, d X) + ∫ X in C, m X
  have hE : ContinuousOn (E F) J :=
    (orbitTensorSq_section_continuousOn5 (fun i j k l => (hF i j k l).continuousOn)).mono hJS
  have hLE (a b : ℝ) : ContinuousOn (E (L a b)) J :=
    (orbitTensorSq_section_continuousOn5 (fun p q r s =>
      (lieDeriv13_smooth5 S.isOpen_collarDomain5 hF
        (contDiff_torusLinGen5 a b).contDiffOn p q r s).continuousOn)).mono hJS
  have hμ : ContinuousOn μ J := (nativeLogDensity_smooth4 S).continuousOn.mono (hJK.trans hKS)
  have hζ : ContinuousOn (fun X => 1/(ρ X)^2) J := by
    apply continuousOn_const.div ((hρ.mono hJK).pow 2)
    intro X hX
    exact pow_ne_zero _ (div_ne_zero (hKS (hJK hX)).2 (collingFactor4_pos S g X).ne')
  have hf : ContinuousOn f J := (continuousOn_const.mul hE).mul hμ
  have hd : ContinuousOn d J := (continuousOn_const.mul
    ((hζ.mul (hLE Ω₁ Ω₂)).add (continuousOn_const.mul ((hLE 1 0).add (hLE 0 1))))).mul hμ
  have hm : ContinuousOn m J := (continuousOn_const.mul
    ((orbitMeanSq_section_continuousOn5 (fun i j k l => (hF i j k l).continuousOn)).mono hJS)).mul hμ
  have hp (X : Vec4) (hX : X ∈ J) :
      boxAverage (fun a b => f (rotT2_4 a b X)) ≤
        boxAverage (fun a b => d (rotT2_4 a b X)) + m X := by
    have h := nativeBundleOrbitPointwise5 hF (embedSection_maps S (hJS hX)) (hcap X hX.2)
    simp only [rot_embed4_5] at h
    have hμrot (a b : ℝ) : μ (rotT2_4 a b X) = μ X :=
      nativeLogDensity_rotation4 S a b (hJS hX)
    have hρrot (a b : ℝ) : ρ (rotT2_4 a b X) = ρ X := by
      unfold ρ calR4
      rw [S.rot_invariant_r a b X (hJS hX), collingFactor4_rotation5 S g a b (hJS hX)]
    have hf' : boxAverage (fun a b => f (rotT2_4 a b X)) =
        τ^2 * boxAverage (fun a b => E F (rotT2_4 a b X)) * μ X := by
      have he : (fun a b => f (rotT2_4 a b X)) =
          fun a b => μ X * (τ^2 * E F (rotT2_4 a b X)) := by
        funext a b
        simp only [f, hμrot]
        ring
      rw [he]
      rw [boxAverage_const_mul5, boxAverage_const_mul5]
      ring
    let e₀ := fun a b => E (L Ω₁ Ω₂) (rotT2_4 a b X)
    let e₁ := fun a b => E (L 1 0) (rotT2_4 a b X)
    let e₂ := fun a b => E (L 0 1) (rotT2_4 a b X)
    have hc₀ : Continuous (Function.uncurry e₀) :=
      orbit_comp_continuous5 hJI (hLE Ω₁ Ω₂) hX
    have hc₁ : Continuous (Function.uncurry e₁) :=
      orbit_comp_continuous5 hJI (hLE 1 0) hX
    have hc₂ : Continuous (Function.uncurry e₂) :=
      orbit_comp_continuous5 hJI (hLE 0 1) hX
    have hd' : boxAverage (fun a b => d (rotT2_4 a b X)) =
        ε*((1/(ρ X)^2)*boxAverage e₀ +
          c*(boxAverage e₁+boxAverage e₂))*μ X := by
      have he : (fun a b => d (rotT2_4 a b X)) =
          fun a b => μ X * (ε*((1/(ρ X)^2)*e₀ a b+c*(e₁ a b+e₂ a b))) := by
        funext a b
        simp only [d,hμrot,hρrot,e₀,e₁,e₂]
        ring
      rw [he]
      have hA : Continuous (Function.uncurry (fun a b => (1/(ρ X)^2)*e₀ a b)) := by
        change Continuous (fun p : ℝ × ℝ => (1/(ρ X)^2)*e₀ p.1 p.2)
        exact continuous_const.mul hc₀
      have hB : Continuous (Function.uncurry (fun a b => c*(e₁ a b+e₂ a b))) := by
        change Continuous (fun p : ℝ × ℝ => c*(e₁ p.1 p.2+e₂ p.1 p.2))
        exact continuous_const.mul (hc₁.add hc₂)
      rw [boxAverage_const_mul5, boxAverage_const_mul5,
        boxAverage_add5 hA hB,
        boxAverage_const_mul5, boxAverage_const_mul5, boxAverage_add5 hc₁ hc₂]
      ring
    rw [hf',hd']
    have hh := mul_le_mul_of_nonneg_right h (nativeLogDensity_pos4 S (hKS hX.1)).le
    simpa only [E,L,e₀,e₁,e₂,ρ,μ,M,m,add_mul] using hh
  have hfA := (orbit_average_continuousOn5 hJI hf).integrableOn_compact (μ := volume) hJ
  have hdA := (orbit_average_continuousOn5 hJI hd).integrableOn_compact (μ := volume) hJ
  have hmI := hm.integrableOn_compact (μ := volume) hJ
  have hint := setIntegral_mono_on hfA (hdA.add hmI) hJ.measurableSet hp
  change (∫ X in J, boxAverage (fun a b => f (rotT2_4 a b X))) ≤
    ∫ X in J, boxAverage (fun a b => d (rotT2_4 a b X)) + m X at hint
  rw [integral_add hdA hmI, nativeOrbitAverage_integral_eq5 hJ hJI hf,
    nativeOrbitAverage_integral_eq5 hJ hJI hd] at hint
  have hz (X : Vec4) (hX : X ∉ K) :
      E F X = 0 ∧ E (L 1 0) X = 0 ∧ E (L 0 1) X = 0 ∧ E (L Ω₁ Ω₂) X = 0 := by
    have hω (i j k l : Fin 5) : L Ω₁ Ω₂ (embed4_5 0 X) i j k l = 0 := by
      dsimp [L]
      rw [lieDeriv13_torus_linear5, (hzero X hX i j k l).2.1,
        (hzero X hX i j k l).2.2, mul_zero, mul_zero, add_zero]
    have h0 (i j k l : Fin 5) := (hzero X hX i j k l).1
    have h1 (i j k l : Fin 5) := (hzero X hX i j k l).2.1
    have h2 (i j k l : Fin 5) := (hzero X hX i j k l).2.2
    have h3 (i j k l : Fin 5) :
        lieDeriv13_5 (torusLinGen5 Ω₁ Ω₂) F (embed4_5 0 X) i j k l = 0 := hω i j k l
    simp [E,orbitTensorSq5,L,h0,h1,h2,h3]
  have hmz (X : Vec4) (hX : X ∉ K) : M X = 0 :=
    nativeMean_outside_support5 hInv (fun Y hY i j k l => (hzero Y hY i j k l).1) hX
  have hreduce {v : Vec4 → ℝ} (hv : ∀ X ∉ K, v X = 0) :
      (∫ X in C, v X) = ∫ X in J, v X :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hC hJC
      (fun X hX => hv X (fun hKX => hX.2 ⟨hKX,hX.1⟩))
  rw [hreduce (v := f) (fun X hX => by simp [f,(hz X hX).1]),
    hreduce (v := d) (fun X hX => by
      simp [d,(hz X hX).2.1,(hz X hX).2.2.1,(hz X hX).2.2.2]),
    hreduce (v := m) (fun X hX => by simp [m,hmz X hX])]
  exact hint

/-- Averaging does not increase the true integrated bundle energy on the
native cap. This is the absorption estimate for the retained zero mode. -/
theorem nativeOrbitMean_integral_le5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ωa Ωb : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ωa Ωb)
    {F : Tensor13Field5}
    (hF : ∀ i j k l, ContinuousOn (fun z => F z i j k l) S.collarDomain5)
    {K : Set Vec4} (hK : IsCompact K) (hKS : K ⊆ nativeSignedShell4 S)
    (hInv : ∀ a b X, X ∈ K → rotT2_4 a b X ∈ K)
    (hzero : ∀ X ∉ K, ∀ i j k l, F (embed4_5 0 X) i j k l = 0)
    (ρcap τ : ℝ) :
    (∫ X in nativeBundleCapRegion5 S g ρcap,
      τ^2 * orbitMeanSq5 F (embed4_5 0 X) * nativeLogDensity4 S X) ≤
    (∫ X in nativeBundleCapRegion5 S g ρcap,
      τ^2 * orbitTensorSq5 F (embed4_5 0 X) * nativeLogDensity4 S X) := by
  let C := nativeBundleCapRegion5 S g ρcap
  let J := K ∩ C
  have hJC : J ⊆ C := inter_subset_right
  have hJK : J ⊆ K := inter_subset_left
  have hJS : J ⊆ S.U_shell := fun X hX => (hKS (hJK hX)).1
  have hC : MeasurableSet C := nativeBundleCapRegion_measurable5 D _
  have hJ : IsCompact J := nativeBundleCap_inter_compact5 D hK hKS ρcap
  have hJI : ∀ a b X, X ∈ J → rotT2_4 a b X ∈ J :=
    fun a b X hX => ⟨hInv a b X hX.1,nativeBundleCapRegion_rotation5 a b hX.2⟩
  let E (X : Vec4) := orbitTensorSq5 F (embed4_5 0 X)
  let M (X : Vec4) := orbitMeanSq5 F (embed4_5 0 X)
  let μ := nativeLogDensity4 S
  let f (X : Vec4) := τ^2 * E X * μ X
  let m (X : Vec4) := τ^2 * M X * μ X
  change (∫ X in C, m X) ≤ ∫ X in C, f X
  have hμ : ContinuousOn μ J := (nativeLogDensity_smooth4 S).continuousOn.mono (hJK.trans hKS)
  have hf : ContinuousOn f J := (continuousOn_const.mul
    ((orbitTensorSq_section_continuousOn5 hF).mono hJS)).mul hμ
  have hm : ContinuousOn m J := (continuousOn_const.mul
    ((orbitMeanSq_section_continuousOn5 hF).mono hJS)).mul hμ
  have hp (X : Vec4) (hX : X ∈ J) :
      m X ≤ boxAverage (fun a b => f (rotT2_4 a b X)) := by
    have h := orbitMeanSq_le_average5 hF (embedSection_maps S (hJS hX))
    simp only [rot_embed4_5] at h
    have hμrot (a b : ℝ) : μ (rotT2_4 a b X) = μ X :=
      nativeLogDensity_rotation4 S a b (hJS hX)
    have he : (fun a b => f (rotT2_4 a b X)) =
      fun a b => μ X*(τ^2*E (rotT2_4 a b X)) := by
      funext a b
      simp only [f,hμrot]
      ring
    rw [he,boxAverage_const_mul5,boxAverage_const_mul5]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg τ))
      (nativeLogDensity_pos4 S (hKS hX.1)).le
    change μ X*(τ^2*M X) ≤ _ at hh
    simpa only [m,mul_comm (τ^2*M X) (μ X)] using hh
  have hint := setIntegral_mono_on (hm.integrableOn_compact (μ := volume) hJ)
    ((orbit_average_continuousOn5 hJI hf).integrableOn_compact (μ := volume) hJ) hJ.measurableSet hp
  rw [nativeOrbitAverage_integral_eq5 hJ hJI hf] at hint
  have hz (X : Vec4) (hX : X ∉ K) : E X = 0 := by
    simp [E,orbitTensorSq5,hzero X hX]
  have hmz (X : Vec4) (hX : X ∉ K) : M X = 0 :=
    nativeMean_outside_support5 hInv hzero hX
  have hreduce {v : Vec4 → ℝ} (hv : ∀ X ∉ K, v X = 0) :
      (∫ X in C, v X) = ∫ X in J, v X :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hC hJC
      (fun X hX => hv X (fun hKX => hX.2 ⟨hKX,hX.1⟩))
  rw [hreduce (v := m) (fun X hX => by simp [m,hmz X hX]),
    hreduce (v := f) (fun X hX => by simp [f,hz X hX])]
  exact hint

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
