/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Integral

public import TruthMines.Core.MeasureTheory.InverseCoset

import TruthMines.Core.MeasureTheory.FactorizationHaar

/-!
# Weil integration from a compact-open subgroup

For a closed unimodular subgroup of a second-countable group, choose a single
right-coset slice in each compact-open double coset. The reciprocal of its
stabilizer mass gives a Borel cutoff of fiber integral one. Push forward the
weighted group Haar measure along the genuine left quotient and use Tonelli.

This is the compact-open construction for the classical Weil formula; see
Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., Lemma 2.49 and
Theorem 2.51. The formula holds for nonnegative functions and for Bochner integrable tests.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.CompactOpenWeil

open _root_.MeasureTheory _root_.MeasureTheory.Measure Topology
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped ENNReal

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {H K : Subgroup G}

omit [MeasurableSpace G] [BorelSpace G] in
private theorem doubleCosetCountable (hK : IsOpen (K : Set G)) :
    Countable (DoubleCoset.Quotient (H : Set G) K) := by
  let _ : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK
  let _ : Countable (G ⧸ K) := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let m : G ⧸ K → DoubleCoset.Quotient (H : Set G) K :=
    Quotient.lift (DoubleCoset.mk H K) (fun x y h =>
      DoubleCoset.eq.mpr ⟨1, H.one_mem, x⁻¹ * y,
        QuotientGroup.leftRel_apply.mp h, by simp⟩)
  exact Function.Surjective.countable (f := m) (fun i =>
    ⟨QuotientGroup.mk i.out, DoubleCoset.out_eq' i⟩)

/-- The slice aK obtained by left translation of the compact-open subgroup. -/
def compactSlice (K : Subgroup G) (a : G) : Set G :=
  (a⁻¹ * ·) ⁻¹' K

/-- The subgroup elements that fix the right coset under left multiplication. -/
def compactStabilizer (H K : Subgroup G) (a : G) : Set H :=
  (fun u : H => a⁻¹ * (u : G) * a) ⁻¹' K

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem isOpen_compactStabilizer (a : G) (hK : IsOpen (K : Set G)) :
    IsOpen (compactStabilizer H K a) :=
  hK.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem isCompact_compactStabilizer (a : G) (hH : IsClosed (H : Set G))
    (hK : IsCompact (K : Set G)) : IsCompact (compactStabilizer H K a) := by
  let e : G ≃ₜ G := (Homeomorph.mulLeft a⁻¹).trans (Homeomorph.mulRight a)
  have hs : IsClosedEmbedding (fun u : H => (u : G)) := IsClosedEmbedding.subtypeVal hH
  change IsCompact ((e ∘ (fun u : H => (u : G))) ⁻¹' (K : Set G))
  exact (e.isClosedEmbedding.comp hs).isCompact_preimage hK

omit [BorelSpace G] [SecondCountableTopology G] in
private theorem stabilizerMass_ne_zero (η : Measure H) [IsHaarMeasure η]
    (a : G) (hK : IsOpen (K : Set G)) :
    η (compactStabilizer H K a) ≠ 0 :=
  (measure_pos_of_nonempty_interior η (by
    rw [(isOpen_compactStabilizer (H := H) a hK).interior_eq]
    exact ⟨1, by simp [compactStabilizer]⟩)).ne'

omit [BorelSpace G] [SecondCountableTopology G] in
private theorem stabilizerMass_ne_top (η : Measure H) [IsHaarMeasure η]
    (a : G) (hH : IsClosed (H : Set G))
    (hK : IsCompact (K : Set G)) :
    η (compactStabilizer H K a) ≠ ∞ :=
  (isCompact_compactStabilizer a hH hK).measure_ne_top

/-- A Borel cutoff of fiber integral one, with one compact-open slice
in each double coset. The reciprocal constant is the Haar mass of its
actual conjugate stabilizer. -/
def compactOpenCutoff (H K : Subgroup G) (η : Measure H) (g : G) : ℝ≥0∞ :=
  ∑' i : DoubleCoset.Quotient (H : Set G) K,
    (compactSlice K i.out).indicator (fun _ => (η (compactStabilizer H K i.out))⁻¹) g

theorem measurable_compactOpenCutoff (η : Measure H) (hK : IsOpen (K : Set G)) :
    Measurable (compactOpenCutoff H K η) := by
  let _ := doubleCosetCountable (H := H) hK
  exact Measurable.tsum (fun i => measurable_const.indicator
    (hK.preimage (continuous_const.mul continuous_id)).measurableSet)

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] in
private theorem compactOpenCutoff_right (η : Measure H) (g : G) (k : K) :
    compactOpenCutoff H K η (g * k) = compactOpenCutoff H K η g := by
  apply tsum_congr
  intro i
  have hₘ : g * (k : G) ∈ compactSlice K i.out ↔ g ∈ compactSlice K i.out := by
    change i.out⁻¹ * (g * (k : G)) ∈ K ↔ i.out⁻¹ * g ∈ K
    rw [← mul_assoc]
    exact K.mul_mem_cancel_right k.prop
  by_cases h : g ∈ compactSlice K i.out
  · rw [Set.indicator_of_mem (hₘ.mpr h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (mt hₘ.mp h), Set.indicator_of_notMem h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] in
private theorem compactOpenCutoff_slice (η : Measure H)
    (i : DoubleCoset.Quotient (H : Set G) K) (u : H) :
    compactOpenCutoff H K η ((u : G) * i.out) =
      (compactStabilizer H K i.out).indicator
        (fun _ => (η (compactStabilizer H K i.out))⁻¹) u := by
  classical
  unfold compactOpenCutoff
  rw [tsum_eq_single i]
  · simp [Set.indicator, compactSlice, compactStabilizer, mul_assoc]
  · intro j hji
    apply Set.indicator_of_notMem
    intro hj
    change j.out⁻¹ * ((u : G) * i.out) ∈ K at hj
    have he : DoubleCoset.mk H K j.out = DoubleCoset.mk H K ((u : G) * i.out) :=
      DoubleCoset.eq.mpr ⟨1, H.one_mem, _, hj, by simp⟩
    exact hji (by simpa only [DoubleCoset.mk_mem_mul, DoubleCoset.out_eq'] using he)

theorem lintegral_compactOpenCutoff (η : Measure H) [IsHaarMeasure η] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (g : G) :
    ∫⁻ u : H, compactOpenCutoff H K η ((u : G) * g) ∂η = 1 := by
  let i := DoubleCoset.mk H K g
  obtain ⟨x,hx,k,hk,he⟩ := DoubleCoset.eq.mp ((DoubleCoset.out_eq' i).trans rfl)
  let u₀ : H := ⟨x,hx⟩
  let k₀ : K := ⟨k,hk⟩
  have hg : g = (u₀ : G) * i.out * (k₀ : G) := he
  have hf := (measurable_compactOpenCutoff η hKo).comp
    (measurable_subtype_coe.mul measurable_const :
      Measurable (fun u : H => (u : G) * i.out))
  calc
    _ = ∫⁻ u : H, compactOpenCutoff H K η ((↑(u*u₀) : G) * i.out) ∂η := by
      apply lintegral_congr
      intro u
      rw [hg]
      rw [← mul_assoc (u : G) ((u₀ : G) * i.out), compactOpenCutoff_right]
      simp only [Subgroup.coe_mul, mul_assoc]
    _ = ∫⁻ u : H, compactOpenCutoff H K η ((u : G) * i.out) ∂η :=
      (measurePreserving_mul_right η u₀).lintegral_comp hf
    _ = (η (compactStabilizer H K i.out))⁻¹ * η (compactStabilizer H K i.out) := by
      simp_rw [compactOpenCutoff_slice]
      exact lintegral_indicator_const (isOpen_compactStabilizer (H := H) i.out hKo).measurableSet _
    _ = 1 := ENNReal.inv_mul_cancel (stabilizerMass_ne_zero η i.out hKo)
      (stabilizerMass_ne_top η i.out hH hKc)

/-- Average a function over an actual fiber of the left quotient. -/
def leftAverage (H : Subgroup G) (η : Measure H) (f : G → ℝ≥0∞)
    (q : G ⧸ H) : ℝ≥0∞ :=
  ∫⁻ u : H, f ((u : G) * q.out⁻¹) ∂η

theorem leftAverage_projection (η : Measure H) [IsMulRightInvariant η]
    {f : G → ℝ≥0∞} (hf : Measurable f) (g : G) :
    leftAverage H η f (inverseCoset H g) = ∫⁻ u : H, f ((u : G) * g) ∂η := by
  let q := inverseCoset H g
  have hq : inverseCoset H q.out⁻¹ = q := InverseCoset.inverseCoset_out_inv H q
  obtain ⟨h, hh⟩ := (inverseCoset_eq_iff H g q.out⁻¹).mp hq.symm
  change (∫⁻ u : H, f ((u : G) * q.out⁻¹) ∂η) = _
  rw [hh]
  simp_rw [← mul_assoc]
  exact (measurePreserving_mul_right η h).lintegral_comp
    (hf.comp (measurable_subtype_coe.mul measurable_const))

theorem measurable_leftAverage (η : Measure H) [SigmaFinite η] [IsMulRightInvariant η]
    {f : G → ℝ≥0∞} (hf : Measurable f) : Measurable (leftAverage H η f) := by
  apply QuotientGroup.measurable_from_quotient.mpr
  have h : Measurable (fun p : G × H => f ((p.2 : G) * p.1⁻¹)) :=
    hf.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst.inv)
  convert h.lintegral_prod_right' (ν := η) using 1
  funext g
  simpa only [Function.comp_apply, inverseCoset, inv_inv] using
    leftAverage_projection η hf g⁻¹

/-- The normalized quotient measure, via a Borel cutoff of fiber mass one. -/
def quotientMeasure (H K : Subgroup G) (μ : Measure G) (η : Measure H) :
    Measure (G ⧸ H) :=
  (μ.withDensity (compactOpenCutoff H K η)).map (inverseCoset H)

/-- The common normalized-cutoff proof of the Weil formula, independent
of how the fiber cutoff was constructed. -/
theorem lintegral_of_normalizedCutoff (H : Subgroup G) (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsMulRightInvariant η]
    [IsInvInvariant η] {c : G → ℝ≥0∞} (hc : Measurable c)
    (hc₁ : ∀ g, (∫⁻ u : H, c ((u : G)*g) ∂η)=1)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q,leftAverage H η f q ∂(μ.withDensity c).map (inverseCoset H)) = ∫⁻ g,f g ∂μ := by
  have hff : Measurable (fun g => leftAverage H η f (inverseCoset H g)) :=
    (measurable_leftAverage η hf).comp (measurable_inverseCoset H)
  rw [lintegral_map (measurable_leftAverage η hf) (measurable_inverseCoset H),
    lintegral_withDensity_eq_lintegral_mul μ hc hff]
  simp_rw [leftAverage_projection η hf]
  change (∫⁻ g, c g * (∫⁻ u : H, f ((u : G) * g) ∂η) ∂μ) = _
  have hm₁ : Measurable (fun z : G × H => c z.1 * f ((z.2 : G) * z.1)) :=
    (hc.comp measurable_fst).mul (hf.comp
      ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst))
  have hm₂ : Measurable (fun z : G × H => c ((↑(z.2⁻¹) : G) * z.1) * f z.1) :=
    (hc.comp ((measurable_subtype_coe.comp measurable_snd.inv).mul measurable_fst)).mul
       (hf.comp measurable_fst)
  calc
    _ = ∫⁻ g, ∫⁻ u : H, c g * f ((u : G) * g) ∂η ∂μ := by
      apply lintegral_congr
      intro g
      have hfg : Measurable (fun u : H => f ((u : G) * g)) :=
        hf.comp (measurable_subtype_coe.mul measurable_const)
      exact (lintegral_const_mul (μ := η) (c g) hfg).symm
    _ = ∫⁻ u : H, ∫⁻ g, c g * f ((u : G) * g) ∂μ ∂η :=
      lintegral_lintegral_swap hm₁.aemeasurable
    _ = ∫⁻ u : H, ∫⁻ g, c ((↑(u⁻¹) : G) * g) * f g ∂μ ∂η := by
      apply lintegral_congr
      intro u
      have ht : Measurable (fun g => c ((↑(u⁻¹) : G) * g) * f g) :=
        (hc.comp (measurable_const_mul (↑(u⁻¹) : G))).mul hf
      simpa only [Function.comp_apply, Subgroup.coe_inv, inv_mul_cancel_left] using
        (measurePreserving_mul_left μ (u : G)).lintegral_comp ht
    _ = ∫⁻ g, ∫⁻ u : H, c ((↑(u⁻¹) : G) * g) * f g ∂η ∂μ :=
      (lintegral_lintegral_swap hm₂.aemeasurable).symm
    _ = ∫⁻ g, ∫⁻ u : H, c ((u : G) * g) * f g ∂η ∂μ := by
      apply lintegral_congr
      intro g
      exact (measurePreserving_inv η).lintegral_comp
        ((hc.comp (measurable_subtype_coe.mul measurable_const)).mul measurable_const)
    _ = ∫⁻ g, f g ∂μ := by
      apply lintegral_congr
      intro g
      have hcg : Measurable (fun u : H => c ((u : G) * g)) :=
        hc.comp (measurable_subtype_coe.mul measurable_const)
      rw [lintegral_mul_const _ hcg]
      rw [hc₁ g, one_mul]

/-- Weil integration on genuine homogeneous spaces, for a closed unimodular
subgroup in a second-countable group with a compact open subgroup. -/
theorem lintegral_quotientMeasure_leftAverage (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, leftAverage H η f q ∂quotientMeasure H K μ η) = ∫⁻ g, f g ∂μ := by
  let D : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨compactStabilizer H K 1, isCompact_compactStabilizer 1 hH hKc⟩, by
      rw [(isOpen_compactStabilizer (H := H) 1 hKo).interior_eq]
      exact ⟨1, by simp [compactStabilizer]⟩⟩
  let _ : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → G)).secondCountableTopology
  let _ : IsInvInvariant η :=
    TruthMines.Core.MeasureTheory.HaarFactorization.invInvariant_of_left_right η D
  exact lintegral_of_normalizedCutoff H μ η (measurable_compactOpenCutoff η hKo)
    (lintegral_compactOpenCutoff η hH hKo hKc) hf


section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The Bochner average over an actual left-quotient fiber. -/
def leftBochnerAverage (H : Subgroup G) (η : Measure H) (f : G → E)
    (q : G ⧸ H) : E :=
  ∫ u : H, f ((u : G) * q.out⁻¹) ∂η

omit [SecondCountableTopology G] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem leftBochnerAverage_projection (η : Measure H) [IsMulRightInvariant η]
    (f : G → E) (g : G) :
    leftBochnerAverage H η f (inverseCoset H g) = ∫ u : H, f ((u : G) * g) ∂η := by
  let q := inverseCoset H g
  have hq : inverseCoset H q.out⁻¹ = q := InverseCoset.inverseCoset_out_inv H q
  obtain ⟨h, hh⟩ := (inverseCoset_eq_iff H g q.out⁻¹).mp hq.symm
  change (∫ u : H, f ((u : G) * q.out⁻¹) ∂η) = _
  rw [hh]
  simp_rw [← mul_assoc]
  exact integral_mul_right_eq_self (μ := η) (fun u : H => f ((u : G) * g)) h

theorem measurable_leftBochnerAverage (η : Measure H) [SigmaFinite η] [IsMulRightInvariant η]
    {f : G → E} (hf : Measurable f) : Measurable (leftBochnerAverage H η f) := by
  apply QuotientGroup.measurable_from_quotient.mpr
  have ht : Measurable (fun p : G × H => f ((p.2 : G) * p.1⁻¹)) :=
    hf.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst.inv)
  convert ht.stronglyMeasurable.integral_prod_right' (ν := η) |>.measurable using 1
  funext g
  simpa only [Function.comp_apply, inverseCoset, inv_inv] using
    leftBochnerAverage_projection η f g⁻¹

/-- A nonnegative Weil formula for a measurable family of representatives gives
Bochner disintegration for integrable tests. The parameter measure may come from
a cutoff on the whole group or from a genuine Iwasawa section. -/
theorem integral_leftBochnerAverage_of_weil {S : Type*} [MeasurableSpace S]
    (μ : Measure G) (η : Measure H) [SigmaFinite η] [IsMulRightInvariant η]
    (ω : Measure S) [SFinite ω] (σ : S → G) (hσ : Measurable σ)
    (hweil : ∀ {t : G → ℝ≥0∞}, Measurable t →
      (∫⁻ q, leftAverage H η t q ∂ω.map (fun x => inverseCoset H (σ x))) = ∫⁻ g, t g ∂μ)
    {f : G → E} (hf : Measurable f) (hfi : Integrable f μ) :
    (∫ q, leftBochnerAverage H η f q ∂ω.map (fun x => inverseCoset H (σ x))) = ∫ g, f g ∂μ := by
  let π : S × H → G := fun p => (p.2 : G) * σ p.1
  have hπ : Measurable π := (measurable_subtype_coe.comp measurable_snd).mul (hσ.comp measurable_fst)
  have hq : Measurable (fun x => inverseCoset H (σ x)) := (measurable_inverseCoset H).comp hσ
  have hp : MeasurePreserving π (ω.prod η) μ := by
    refine ⟨hπ, ?_⟩
    apply Measure.ext_of_lintegral
    intro t ht
    calc
      _ = ∫⁻ p, t (π p) ∂ω.prod η := lintegral_map ht hπ
      _ = ∫⁻ x, ∫⁻ u : H, t ((u : G) * σ x) ∂η ∂ω := lintegral_prod _ (ht.comp hπ).aemeasurable
      _ = ∫⁻ q, leftAverage H η t q ∂ω.map (fun x => inverseCoset H (σ x)) := by
        rw [lintegral_map (measurable_leftAverage η ht) hq]
        exact lintegral_congr (fun x => (leftAverage_projection η ht (σ x)).symm)
      _ = _ := hweil ht
  rw [integral_map hq.aemeasurable (measurable_leftBochnerAverage η hf).stronglyMeasurable.aestronglyMeasurable]
  simp_rw [leftBochnerAverage_projection η f]
  change (∫ x, ∫ u : H, (f ∘ π) (x,u) ∂η ∂ω) = _
  have hi : Integrable (f ∘ π) (ω.prod η) := (hp.integrable_comp hfi.aestronglyMeasurable).2 hfi
  rw [← integral_prod (f ∘ π) hi]
  calc
    _ = ∫ g, f g ∂(ω.prod η).map π :=
      (integral_map_of_stronglyMeasurable hp.measurable hf.stronglyMeasurable).symm
    _ = _ := by rw [hp.map_eq]

/-- The same genuine Weil measure integrates Bochner integrable tests, including
the complex-valued integrands in local zeta integrals. -/
theorem integral_quotientMeasure_leftBochnerAverage (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {f : G → E} (hf : Measurable f) (hfi : Integrable f μ) :
    (∫ q, leftBochnerAverage H η f q ∂quotientMeasure H K μ η) = ∫ g, f g ∂μ :=
  integral_leftBochnerAverage_of_weil μ η (μ.withDensity (compactOpenCutoff H K η)) id measurable_id
    (fun ht => lintegral_quotientMeasure_leftAverage μ η hH hKo hKc ht) hf hfi

end Bochner


/-- A measurable cutoff with fiber mass one realizes any measurable quotient
test as a fiber average. No compact-open subgroup is required. -/
theorem leftAverage_mul_pullback_of_cutoff (η : Measure H) [IsMulRightInvariant η]
    {c : G → ℝ≥0∞} (hc : Measurable c) (hc₁ : ∀ g, (∫⁻ u : H, c ((u : G) * g) ∂η) = 1)
    {f : G ⧸ H → ℝ≥0∞} (hf : Measurable f) :
    leftAverage H η (fun g => c g * f (inverseCoset H g)) = f := by
  funext q
  obtain ⟨g, rfl⟩ := inverseCoset_surj H q
  have ht : Measurable (fun g => c g * f (inverseCoset H g)) :=
    hc.mul (hf.comp (measurable_inverseCoset H))
  rw [leftAverage_projection η ht]
  simp_rw [inverseCoset_subgroup_mul H]
  have hu : Measurable (fun u : H => c ((u : G) * g)) :=
    hc.comp (measurable_subtype_coe.mul measurable_const)
  rw [lintegral_mul_const _ hu, hc₁ g, one_mul]

theorem leftAverage_cutoff_mul_pullback (η : Measure H)
    [IsHaarMeasure η] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {f : G ⧸ H → ℝ≥0∞} (hf : Measurable f) :
    leftAverage H η (fun g => compactOpenCutoff H K η g * f (inverseCoset H g)) = f :=
  leftAverage_mul_pullback_of_cutoff η (measurable_compactOpenCutoff η hKo)
    (lintegral_compactOpenCutoff η hH hKo hKc) hf

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] in
/-- Two Weil disintegrations with the same group and subgroup measures
agree whenever measurable quotient tests can be realized as fiber averages. -/
theorem eq_of_weil_leftAverage (μ : Measure G) (η : Measure H) {ν ξ : Measure (G ⧸ H)}
    (hsurj : ∀ f : G ⧸ H → ℝ≥0∞, Measurable f →
      ∃ t : G → ℝ≥0∞, Measurable t ∧ leftAverage H η t = f)
    (hν : ∀ {t : G → ℝ≥0∞}, Measurable t → (∫⁻ q, leftAverage H η t q ∂ν) = ∫⁻ g, t g ∂μ)
    (hξ : ∀ {t : G → ℝ≥0∞}, Measurable t → (∫⁻ q, leftAverage H η t q ∂ξ) = ∫⁻ g, t g ∂μ) :
    ν = ξ := by
  apply Measure.ext_of_lintegral
  intro f hf
  obtain ⟨t, ht, rfl⟩ := hsurj f hf
  exact (hν ht).trans (hξ ht).symm

/-- A measure satisfying the Weil formula for all nonnegative measurable
test functions must be this normalized quotient measure. -/
theorem quotientMeasure_unique (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (ν : Measure (G ⧸ H))
    (hν : ∀ {f : G → ℝ≥0∞}, Measurable f →
      (∫⁻ q, leftAverage H η f q ∂ν) = ∫⁻ g, f g ∂μ) :
    ν = quotientMeasure H K μ η := by
  apply eq_of_weil_leftAverage μ η _ hν (fun hf => lintegral_quotientMeasure_leftAverage μ η hH hKo hKc hf)
  intro f hf
  exact ⟨_, (measurable_compactOpenCutoff η hKo).mul (hf.comp (measurable_inverseCoset H)),
    leftAverage_cutoff_mul_pullback η hH hKo hKc hf⟩

/-- The compact-open subgroup used to normalize the auxiliary cutoff
does not enter the quotient measure. -/
theorem quotientMeasure_eq_of_compactOpen (μ : Measure G) (η : Measure H) {L : Subgroup G}
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G))
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hLo : IsOpen (L : Set G)) (hLc : IsCompact (L : Set G)) :
    quotientMeasure H K μ η = quotientMeasure H L μ η :=
  quotientMeasure_unique μ η hH hLo hLc _ (fun hf =>
    lintegral_quotientMeasure_leftAverage μ η hH hKo hKc hf)

/-- Right invariance passes to any left-quotient Weil disintegration which
is unique on nonnegative measurable tests. -/
theorem rightTranslation_of_weil_leftAverage (μ : Measure G) [IsMulRightInvariant μ]
    (η : Measure H) [SigmaFinite η] [IsMulRightInvariant η] (ν : Measure (G ⧸ H))
    (hweil : ∀ {f : G → ℝ≥0∞}, Measurable f →
      (∫⁻ q, leftAverage H η f q ∂ν) = ∫⁻ g, f g ∂μ)
    (hunique : ∀ ξ : Measure (G ⧸ H), (∀ {f : G → ℝ≥0∞}, Measurable f →
      (∫⁻ q, leftAverage H η f q ∂ξ) = ∫⁻ g, f g ∂μ) → ξ = ν) (a : G) :
    Measure.map (a⁻¹ • ·) ν = ν := by
  apply hunique
  intro f hf
  let t : G → ℝ≥0∞ := fun g => f (g * a)
  have ht : Measurable t := hf.comp (measurable_mul_const a)
  have hA : (fun q : G ⧸ H => leftAverage H η f (a⁻¹ • q)) = leftAverage H η t := by
    funext q
    let g := q.out⁻¹
    have hq : inverseCoset H g = q := InverseCoset.inverseCoset_out_inv H q
    have ha : a⁻¹ • q = inverseCoset H (g * a) := by
      rw [← hq]
      exact (InverseCoset.inverseCoset_mul H g a).symm
    rw [ha, ← hq, leftAverage_projection η hf, leftAverage_projection η ht]
    simp [t, mul_assoc]
  have hm : Measurable (fun q : G ⧸ H => a⁻¹ • q) :=
    QuotientGroup.measurable_from_quotient.mpr (by
      change Measurable (fun g : G => (QuotientGroup.mk (a⁻¹ * g) : G ⧸ H))
      exact QuotientGroup.measurable_coe.comp (measurable_const_mul _))
  rw [lintegral_map (measurable_leftAverage η hf) hm, hA,
    hweil ht]
  exact (measurePreserving_mul_right μ a).lintegral_comp hf

/-- Right multiplication on the left quotient is the reciprocal of
ordinary left multiplication on its right-coset presentation. -/
theorem quotientMeasure_rightTranslation (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    [SigmaFinite η] [IsHaarMeasure η] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (a : G) :
    Measure.map (a⁻¹ • ·) (quotientMeasure H K μ η) = quotientMeasure H K μ η :=
  rightTranslation_of_weil_leftAverage μ η _ (fun hf => lintegral_quotientMeasure_leftAverage μ η hH hKo hKc hf)
    (quotientMeasure_unique μ η hH hKo hKc) a

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem isOpen_compactSlice (a : G) (hK : IsOpen (K : Set G)) :
    IsOpen (compactSlice K a) := hK.preimage (continuous_const.mul continuous_id)

omit [SecondCountableTopology G] in
private theorem measurableSet_inverseCoset_image_of_isOpen {S : Set G} (hS : IsOpen S) :
    MeasurableSet (inverseCoset H '' S) := by
  change MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' (inverseCoset H '' S))
  exact ((InverseCoset.isOpenMap_inverseCoset H S hS).preimage
    (QuotientGroup.continuous_mk (N := H))).measurableSet

theorem leftAverage_on_compactSlice (η : Measure H) [IsMulRightInvariant η]
    (a : G) (hKo : IsOpen (K : Set G))
    {f : G ⧸ H → ℝ≥0∞} (hf : Measurable f) :
    leftAverage H η ((compactSlice K a).indicator (fun g => f (inverseCoset H g))) =
      (inverseCoset H '' compactSlice K a).indicator (fun q => f q * η (compactStabilizer H K a)) := by
  let S := compactSlice K a
  let t := S.indicator (fun g => f (inverseCoset H g))
  have ht : Measurable t := (hf.comp (measurable_inverseCoset H)).indicator
    (isOpen_compactSlice a hKo).measurableSet
  funext q
  by_cases hq : q ∈ inverseCoset H '' S
  · obtain ⟨g,hg,rfl⟩ := hq
    have hq' : inverseCoset H g ∈ inverseCoset H '' S := ⟨g,hg,rfl⟩
    rw [Set.indicator_of_mem hq', leftAverage_projection η ht]
    have he (u : H) : t ((u : G) * g) =
        (compactStabilizer H K a).indicator (fun _ => f (inverseCoset H g)) u := by
      have hs : (u : G) * g ∈ S ↔ u ∈ compactStabilizer H K a := by
        change a⁻¹ * ((u : G) * g) ∈ K ↔ a⁻¹ * (u : G) * a ∈ K
        have hg' : a⁻¹ * g ∈ K := hg
        rw [show a⁻¹ * ((u : G) * g) = (a⁻¹ * (u : G) * a) * (a⁻¹ * g) by group]
        exact K.mul_mem_cancel_right hg'
      change S.indicator (fun x => f (inverseCoset H x)) ((u : G) * g) = _
      by_cases h : u ∈ compactStabilizer H K a
      · rw [Set.indicator_of_mem (hs.mpr h), Set.indicator_of_mem h, inverseCoset_subgroup_mul H]
      · rw [Set.indicator_of_notMem (mt hs.mp h), Set.indicator_of_notMem h]
    simp_rw [he]
    exact lintegral_indicator_const (isOpen_compactStabilizer (H := H) a hKo).measurableSet _
  · rw [Set.indicator_of_notMem hq]
    let g := q.out⁻¹
    have hg : inverseCoset H g = q := InverseCoset.inverseCoset_out_inv H q
    rw [← hg, leftAverage_projection η ht]
    have he (u : H) : t ((u : G) * g) = 0 := by
      apply Set.indicator_of_notMem
      intro hu
      exact hq ⟨(u : G) * g, hu, (inverseCoset_subgroup_mul H u g).trans hg⟩
    simp_rw [he, lintegral_zero]

/-- On any hyperspecial orbit of a coset, not just the identity orbit,
the Weil measure is the pushforward of group Haar on the corresponding
slice divided by the mass of its unipotent stabilizer. -/
theorem quotientMeasure_restrict_compactSlice (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (a : G) :
    (quotientMeasure H K μ η).restrict (inverseCoset H '' compactSlice K a) =
      (η (compactStabilizer H K a))⁻¹ • ((μ.restrict (compactSlice K a)).map (inverseCoset H)) := by
  refine Measure.ext (fun S hS => ?_)
  let A := compactSlice K a
  let Q := inverseCoset H '' A
  let d := η (compactStabilizer H K a)
  have hA : IsOpen A := isOpen_compactSlice a hKo
  have hQ : MeasurableSet Q := measurableSet_inverseCoset_image_of_isOpen hA
  have hd : d⁻¹ * d = 1 := ENNReal.inv_mul_cancel (stabilizerMass_ne_zero η a hKo)
    (stabilizerMass_ne_top η a hH hKc)
  let f : G ⧸ H → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  let k := fun q => d⁻¹ * f q
  have hk : Measurable k := measurable_const.mul hf
  let t := A.indicator (fun g => k (inverseCoset H g))
  have ht : Measurable t := (hk.comp (measurable_inverseCoset H)).indicator hA.measurableSet
  calc
    _ = ∫⁻ q, f q ∂(quotientMeasure H K μ η).restrict Q := (lintegral_indicator_one hS).symm
    _ = ∫⁻ q, leftAverage H η t q ∂quotientMeasure H K μ η := by
      rw [leftAverage_on_compactSlice η a hKo hk, lintegral_indicator hQ]
      apply lintegral_congr
      intro q
      change f q = (d⁻¹ * f q) * d
      calc
        _ = f q * (d⁻¹ * d) := by rw [hd, mul_one]
        _ = _ := by ac_rfl
    _ = ∫⁻ g, t g ∂μ := lintegral_quotientMeasure_leftAverage μ η hH hKo hKc ht
    _ = ∫⁻ g in A, d⁻¹ * f (inverseCoset H g) ∂μ := lintegral_indicator hA.measurableSet _
    _ = _ := by
      change (∫⁻ g, d⁻¹ * (f ∘ inverseCoset H) g ∂μ.restrict A) =
        (d⁻¹ • ((μ.restrict A).map (inverseCoset H))) S
      calc
        _ = d⁻¹ * ∫⁻ g, (f ∘ inverseCoset H) g ∂μ.restrict A :=
          lintegral_const_mul _ (hf.comp (measurable_inverseCoset H))
        _ = d⁻¹ * ∫⁻ q, f q ∂(μ.restrict A).map (inverseCoset H) :=
          congrArg (d⁻¹ * ·) (lintegral_map hf (measurable_inverseCoset H)).symm
        _ = _ := by rw [lintegral_indicator_one hS, Measure.smul_apply, smul_eq_mul]

/-- The measure on the distinguished compact-open orbit when the original
subgroup Haar is normalized on its stabilizer. -/
theorem quotientMeasure_restrict_image (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hη : η (K.comap H.subtype : Set H) = 1) :
    (quotientMeasure H K μ η).restrict (inverseCoset H '' (K : Set G)) =
      (μ.restrict (K : Set G)).map (inverseCoset H) := by
  have hA : compactSlice K (1 : G) = K := by ext; simp [compactSlice]
  have hB : compactStabilizer H K (1 : G) = (K.comap H.subtype : Set H) := by
    ext u
    change (1 : G)⁻¹ * (u : G) * 1 ∈ K ↔ (u : G) ∈ K
    simp
  simpa only [hA, hB, hη, inv_one, one_smul] using
    quotientMeasure_restrict_compactSlice μ η hH hKo hKc 1



end

section DoubleCosetSum
open Set Function
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {C H : Subgroup G}

/-- The actual quotient integral of a nonnegative bi-invariant function
is the weighted sum over genuine compact-open double cosets. -/
theorem lintegral_descend_eq_tsum (μ : Measure G) [IsMulLeftInvariant μ]
    (η : Measure C) (ho : IsOpen (H : Set G)) {f : G→ℝ≥0∞} (hf : Measurable f)
    (hC : ∀ (c : C) g, f ((c:G)*g)=f g)
    (hH : ∀ (h : H) g, f (g*(h:G))=f g) :
    ∫⁻ q, descend C f hC q ∂quotientMeasure C H μ η =
      ∑' i : DoubleCoset.Quotient (C : Set G) H,
        (η (compactStabilizer C H i.out))⁻¹ * f i.out * μ H := by
  let _ := doubleCosetCountable (H:=C) ho
  let I := DoubleCoset.Quotient (C : Set G) H
  let d (i : I) := (η (compactStabilizer C H i.out))⁻¹
  let S (i : I) := compactSlice H i.out
  let k (i : I) : G→ℝ≥0∞ := (S i).indicator (fun _ => d i * f i.out)
  have hmeas (i : I) : Measurable (k i) :=
    measurable_const.indicator ((isOpen_compactSlice i.out ho).measurableSet)
  have hc : Measurable (compactOpenCutoff C H η) := measurable_compactOpenCutoff η ho
  have hd : Measurable (descend C f hC) := measurable_descend C hf hC
  rw [quotientMeasure,lintegral_map hd (measurable_inverseCoset C)]
  simp only [descend_inverseCoset]
  rw [lintegral_withDensity_eq_lintegral_mul μ hc hf]
  have he : (fun g => compactOpenCutoff C H η g * f g) = fun g => ∑' i : I, k i g := by
    funext g
    rw [compactOpenCutoff,← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro i
    change (S i).indicator (fun _ => d i) g * f g = (S i).indicator (fun _ => d i * f i.out) g
    by_cases hg : g ∈ S i
    · rw [Set.indicator_of_mem hg,Set.indicator_of_mem hg]
      let h : H := ⟨i.out⁻¹*g,hg⟩
      have hg' : g=i.out*(h:G) := by simp [h]
      rw [hg',hH]
    · rw [Set.indicator_of_notMem hg,Set.indicator_of_notMem hg,zero_mul]
  change (∫⁻ g, compactOpenCutoff C H η g * f g ∂μ) = _
  rw [he,lintegral_tsum (fun i => (hmeas i).aemeasurable)]
  apply tsum_congr
  intro i
  change (∫⁻ g, (S i).indicator (fun _ => d i * f i.out) g ∂μ) = _
  rw [lintegral_indicator_const (isOpen_compactSlice i.out ho).measurableSet]
  change d i * f i.out * μ ((fun g => i.out⁻¹*g) ⁻¹' (H : Set G)) = _
  rw [measure_preimage_mul]

omit [SecondCountableTopology G] in
/-- Changing a representative in the same double coset preserves the
centralizer stabilizer mass when its Haar is bi-invariant. -/
theorem compactStabilizer_mass_eq (η : Measure C) [IsMulLeftInvariant η] [IsMulRightInvariant η]
    (a b : G) (h : DoubleCoset.mk C H a=DoubleCoset.mk C H b) :
    η (compactStabilizer C H a) = η (compactStabilizer C H b) := by
  obtain ⟨c,hc,k,hk,he⟩ := DoubleCoset.eq.mp h
  let c₀ : C := ⟨c,hc⟩
  have hS : compactStabilizer C H b =
      (fun z : C => c₀⁻¹ * z * c₀) ⁻¹' compactStabilizer C H a := by
    ext z
    change b⁻¹*(z:G)*b ∈ H ↔ a⁻¹*(c⁻¹*(z:G)*c)*a∈H
    rw [he]
    have he' : (c*a*k)⁻¹*(z:G)*(c*a*k) = k⁻¹*(a⁻¹*(c⁻¹*(z:G)*c)*a)*k := by group
    rw [he',H.mul_mem_cancel_right hk,H.mul_mem_cancel_left (H.inv_mem hk)]
  rw [hS,show (fun z : C => c₀⁻¹*z*c₀) ⁻¹' compactStabilizer C H a =
    (fun z : C => c₀⁻¹*z) ⁻¹' ((fun z : C => z*c₀) ⁻¹' compactStabilizer C H a) from rfl,
    measure_preimage_mul,measure_preimage_mul_right]


end DoubleCosetSum

end TruthMines.Core.MeasureTheory.CompactOpenWeil
