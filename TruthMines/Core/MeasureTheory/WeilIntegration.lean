/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Integral

public import TruthMines.Core.MeasureTheory.InverseCoset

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
private theorem isOpen_compactStabilizer (a : G) (hK : IsOpen (K : Set G)) :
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

/-- The actual quotient by left cosets, using the canonical inversion into right cosets. -/
abbrev leftProjection (H : Subgroup G) (g : G) : G ⧸ H :=
  InverseCoset.inverseCoset H g

omit [SecondCountableTopology G] in
theorem measurable_leftProjection (H : Subgroup G) :
    Measurable (leftProjection H : G → G ⧸ H) :=
  QuotientGroup.measurable_coe.comp measurable_inv

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem leftProjection_eq_iff (g h : G) :
    leftProjection H g = leftProjection H h ↔ ∃ u : H, h = (u : G) * g :=
  InverseCoset.inverseCoset_eq_iff H g h

/-- Average a function over an actual fiber of the left quotient. -/
def leftAverage (H : Subgroup G) (η : Measure H) (f : G → ℝ≥0∞)
    (q : G ⧸ H) : ℝ≥0∞ :=
  ∫⁻ u : H, f ((u : G) * q.out⁻¹) ∂η

theorem leftAverage_projection (η : Measure H) [IsMulRightInvariant η]
    {f : G → ℝ≥0∞} (hf : Measurable f) (g : G) :
    leftAverage H η f (leftProjection H g) = ∫⁻ u : H, f ((u : G) * g) ∂η := by
  let q := leftProjection H g
  have hq : leftProjection H q.out⁻¹ = q := InverseCoset.inverseCoset_out_inv H q
  obtain ⟨h, hh⟩ := (leftProjection_eq_iff g q.out⁻¹).mp hq.symm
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
  simpa only [Function.comp_apply, leftProjection, InverseCoset.inverseCoset, inv_inv] using
    leftAverage_projection η hf g⁻¹

/-- The normalized quotient measure, via a Borel cutoff of fiber mass one. -/
def quotientMeasure (H K : Subgroup G) (μ : Measure G) (η : Measure H) :
    Measure (G ⧸ H) :=
  (μ.withDensity (compactOpenCutoff H K η)).map (leftProjection H)

/-- Weil integration on genuine homogeneous spaces, for a closed unimodular
subgroup in a second-countable group with a compact open subgroup. -/
theorem lintegral_quotientMeasure_leftAverage (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η] [IsInvInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, leftAverage H η f q ∂quotientMeasure H K μ η) = ∫⁻ g, f g ∂μ := by
  let c := compactOpenCutoff H K η
  have hc : Measurable c := measurable_compactOpenCutoff η hKo
  have hff : Measurable (fun g => leftAverage H η f (leftProjection H g)) :=
    (measurable_leftAverage η hf).comp (measurable_leftProjection H)
  rw [quotientMeasure, lintegral_map (measurable_leftAverage η hf) (measurable_leftProjection H),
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
      rw [lintegral_compactOpenCutoff η hH hKo hKc, one_mul]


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
    leftBochnerAverage H η f (leftProjection H g) = ∫ u : H, f ((u : G) * g) ∂η := by
  let q := leftProjection H g
  have hq : leftProjection H q.out⁻¹ = q := InverseCoset.inverseCoset_out_inv H q
  obtain ⟨h, hh⟩ := (leftProjection_eq_iff g q.out⁻¹).mp hq.symm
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
  simpa only [Function.comp_apply, leftProjection, InverseCoset.inverseCoset, inv_inv] using
    leftBochnerAverage_projection η f g⁻¹

/-- Multiplication pushes the product of cutoff-weighted Haar and fiber Haar
to the original group Haar. This is precisely the nonnegative Weil formula
at indicator functions. -/
private theorem measurePreserving_mul_weightedProduct (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η] [IsInvInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) :
    MeasurePreserving (fun p : G × H => (p.2 : G) * p.1)
      ((μ.withDensity (compactOpenCutoff H K η)).prod η) μ := by
  let ω := μ.withDensity (compactOpenCutoff H K η)
  let π : G × H → G := fun p => (p.2 : G) * p.1
  have hπ : Measurable π := (measurable_subtype_coe.comp measurable_snd).mul measurable_fst
  refine ⟨hπ, Measure.ext (fun S hS => ?_)⟩
  rw [Measure.map_apply hπ hS]
  let f : G → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  change (ω.prod η) (π ⁻¹' S) = μ S
  calc
    _ = ∫⁻ p, f (π p) ∂ω.prod η := by
      rw [← lintegral_indicator_one (hπ hS)]
      apply lintegral_congr
      intro p
      rfl
    _ = ∫⁻ g, ∫⁻ u : H, f ((u : G) * g) ∂η ∂ω :=
      lintegral_prod _ (hf.comp hπ).aemeasurable
    _ = ∫⁻ q, leftAverage H η f q ∂quotientMeasure H K μ η := by
      rw [quotientMeasure, lintegral_map (measurable_leftAverage η hf) (measurable_leftProjection H)]
      simp_rw [leftAverage_projection η hf]
      rfl
    _ = ∫⁻ g, f g ∂μ := lintegral_quotientMeasure_leftAverage μ η hH hKo hKc hf
    _ = μ S := lintegral_indicator_one hS

/-- The same genuine Weil measure integrates Bochner integrable tests, including
the complex-valued integrands in local zeta integrals. -/
theorem integral_quotientMeasure_leftBochnerAverage (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η] [IsInvInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {f : G → E} (hf : Measurable f) (hfi : Integrable f μ) :
    (∫ q, leftBochnerAverage H η f q ∂quotientMeasure H K μ η) = ∫ g, f g ∂μ := by
  let ω := μ.withDensity (compactOpenCutoff H K η)
  let π : G × H → G := fun p => (p.2 : G) * p.1
  let hp : MeasurePreserving π (ω.prod η) μ :=
    measurePreserving_mul_weightedProduct μ η hH hKo hKc
  rw [quotientMeasure, integral_map (measurable_leftProjection H).aemeasurable
    (measurable_leftBochnerAverage η hf).stronglyMeasurable.aestronglyMeasurable]
  simp_rw [leftBochnerAverage_projection η f]
  change (∫ g, ∫ u : H, (f ∘ π) (g, u) ∂η ∂ω) = _
  have hi : Integrable (f ∘ π) (ω.prod η) :=
    (hp.integrable_comp hfi.aestronglyMeasurable).2 hfi
  rw [← integral_prod (f ∘ π) hi]
  calc
    _ = ∫ g, f g ∂(ω.prod η).map π :=
      (integral_map_of_stronglyMeasurable hp.measurable hf.stronglyMeasurable).symm
    _ = _ := by rw [hp.map_eq]

end Bochner


omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem leftProjection_mul_subgroup (u : H) (g : G) :
    leftProjection H ((u : G) * g) = leftProjection H g :=
  ((leftProjection_eq_iff g ((u : G) * g)).2 ⟨u, rfl⟩).symm

theorem leftAverage_cutoff_mul_pullback (η : Measure H)
    [IsHaarMeasure η] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {f : G ⧸ H → ℝ≥0∞} (hf : Measurable f) :
    leftAverage H η (fun g => compactOpenCutoff H K η g * f (leftProjection H g)) = f := by
  funext q
  let g := q.out⁻¹
  have hq : leftProjection H g = q := InverseCoset.inverseCoset_out_inv H q
  have hc := measurable_compactOpenCutoff η hKo
  conv_lhs => rw [← hq]
  have ht : Measurable (fun g => compactOpenCutoff H K η g * f (leftProjection H g)) :=
    hc.mul (hf.comp (measurable_leftProjection H))
  rw [leftAverage_projection η ht]
  simp_rw [leftProjection_mul_subgroup]
  have ht : Measurable (fun u : H => compactOpenCutoff H K η ((u : G) * g)) :=
    hc.comp (measurable_subtype_coe.mul measurable_const)
  rw [lintegral_mul_const _ ht, lintegral_compactOpenCutoff η hH hKo hKc, one_mul, hq]

/-- A measure satisfying the Weil formula for all nonnegative measurable
test functions must be this normalized quotient measure. -/
theorem quotientMeasure_unique (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η] [IsInvInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (ν : Measure (G ⧸ H))
    (hν : ∀ {f : G → ℝ≥0∞}, Measurable f →
      (∫⁻ q, leftAverage H η f q ∂ν) = ∫⁻ g, f g ∂μ) :
    ν = quotientMeasure H K μ η := by
  refine Measure.ext (fun S hS => ?_)
  let f : G ⧸ H → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  let t : G → ℝ≥0∞ := fun g => compactOpenCutoff H K η g * f (leftProjection H g)
  have ht : Measurable t :=
    (measurable_compactOpenCutoff η hKo).mul (hf.comp (measurable_leftProjection H))
  have he : leftAverage H η t = f := leftAverage_cutoff_mul_pullback η hH hKo hKc hf
  calc
    ν S = ∫⁻ q, leftAverage H η t q ∂ν := by rw [he]; exact (lintegral_indicator_one hS).symm
    _ = ∫⁻ g, t g ∂μ := hν ht
    _ = ∫⁻ q, leftAverage H η t q ∂quotientMeasure H K μ η :=
      (lintegral_quotientMeasure_leftAverage μ η hH hKo hKc ht).symm
    _ = quotientMeasure H K μ η S := by rw [he]; exact lintegral_indicator_one hS

/-- The compact-open subgroup used to normalize the auxiliary cutoff
does not enter the quotient measure. -/
theorem quotientMeasure_eq_of_compactOpen (μ : Measure G) (η : Measure H) {L : Subgroup G}
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η] [IsInvInvariant η]
    (hH : IsClosed (H : Set G))
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hLo : IsOpen (L : Set G)) (hLc : IsCompact (L : Set G)) :
    quotientMeasure H K μ η = quotientMeasure H L μ η :=
  quotientMeasure_unique μ η hH hLo hLc _ (fun hf =>
    lintegral_quotientMeasure_leftAverage μ η hH hKo hKc hf)

/-- Right multiplication on the left quotient is the reciprocal of
ordinary left multiplication on its right-coset presentation. -/
theorem quotientMeasure_rightTranslation (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    [SigmaFinite η] [IsHaarMeasure η] [IsMulRightInvariant η] [IsInvInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (a : G) :
    Measure.map (a⁻¹ • ·) (quotientMeasure H K μ η) = quotientMeasure H K μ η := by
  refine quotientMeasure_unique μ η hH hKo hKc _ ?_
  intro f hf
  let t : G → ℝ≥0∞ := fun g => f (g * a)
  have ht : Measurable t := hf.comp (measurable_mul_const a)
  have hA : (fun q : G ⧸ H => leftAverage H η f (a⁻¹ • q)) = leftAverage H η t := by
    funext q
    let g := q.out⁻¹
    have hq : leftProjection H g = q := InverseCoset.inverseCoset_out_inv H q
    have ha : a⁻¹ • q = leftProjection H (g * a) := by
      rw [← hq]
      exact (InverseCoset.inverseCoset_mul H g a).symm
    rw [ha, ← hq, leftAverage_projection η hf, leftAverage_projection η ht]
    simp [t, mul_assoc]
  have hm : Measurable (fun q : G ⧸ H => a⁻¹ • q) :=
    QuotientGroup.measurable_from_quotient.mpr (by
      change Measurable (fun g : G => (QuotientGroup.mk (a⁻¹ * g) : G ⧸ H))
      exact QuotientGroup.measurable_coe.comp (measurable_const_mul _))
  rw [lintegral_map (measurable_leftAverage η hf) hm, hA,
    lintegral_quotientMeasure_leftAverage μ η hH hKo hKc ht]
  exact (measurePreserving_mul_right μ a).lintegral_comp hf


omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem isOpen_compactSlice (a : G) (hK : IsOpen (K : Set G)) :
    IsOpen (compactSlice K a) := hK.preimage (continuous_const.mul continuous_id)

omit [SecondCountableTopology G] in
private theorem measurableSet_leftProjection_image_of_isOpen {S : Set G} (hS : IsOpen S) :
    MeasurableSet (leftProjection H '' S) := by
  change MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' (leftProjection H '' S))
  exact ((InverseCoset.isOpenMap_inverseCoset H S hS).preimage
    (QuotientGroup.continuous_mk (N := H))).measurableSet

theorem leftAverage_on_compactSlice (η : Measure H) [IsMulRightInvariant η]
    (a : G) (hKo : IsOpen (K : Set G))
    {f : G ⧸ H → ℝ≥0∞} (hf : Measurable f) :
    leftAverage H η ((compactSlice K a).indicator (fun g => f (leftProjection H g))) =
      (leftProjection H '' compactSlice K a).indicator (fun q => f q * η (compactStabilizer H K a)) := by
  let S := compactSlice K a
  let t := S.indicator (fun g => f (leftProjection H g))
  have ht : Measurable t := (hf.comp (measurable_leftProjection H)).indicator
    (isOpen_compactSlice a hKo).measurableSet
  funext q
  by_cases hq : q ∈ leftProjection H '' S
  · obtain ⟨g,hg,rfl⟩ := hq
    have hq' : leftProjection H g ∈ leftProjection H '' S := ⟨g,hg,rfl⟩
    rw [Set.indicator_of_mem hq', leftAverage_projection η ht]
    have he (u : H) : t ((u : G) * g) =
        (compactStabilizer H K a).indicator (fun _ => f (leftProjection H g)) u := by
      have hs : (u : G) * g ∈ S ↔ u ∈ compactStabilizer H K a := by
        change a⁻¹ * ((u : G) * g) ∈ K ↔ a⁻¹ * (u : G) * a ∈ K
        have hg' : a⁻¹ * g ∈ K := hg
        rw [show a⁻¹ * ((u : G) * g) = (a⁻¹ * (u : G) * a) * (a⁻¹ * g) by group]
        exact K.mul_mem_cancel_right hg'
      change S.indicator (fun x => f (leftProjection H x)) ((u : G) * g) = _
      by_cases h : u ∈ compactStabilizer H K a
      · rw [Set.indicator_of_mem (hs.mpr h), Set.indicator_of_mem h, leftProjection_mul_subgroup]
      · rw [Set.indicator_of_notMem (mt hs.mp h), Set.indicator_of_notMem h]
    simp_rw [he]
    exact lintegral_indicator_const (isOpen_compactStabilizer (H := H) a hKo).measurableSet _
  · rw [Set.indicator_of_notMem hq]
    let g := q.out⁻¹
    have hg : leftProjection H g = q := InverseCoset.inverseCoset_out_inv H q
    rw [← hg, leftAverage_projection η ht]
    have he (u : H) : t ((u : G) * g) = 0 := by
      apply Set.indicator_of_notMem
      intro hu
      exact hq ⟨(u : G) * g, hu, (leftProjection_mul_subgroup u g).trans hg⟩
    simp_rw [he, lintegral_zero]

/-- On any hyperspecial orbit of a coset, not just the identity orbit,
the Weil measure is the pushforward of group Haar on the corresponding
slice divided by the mass of its unipotent stabilizer. -/
theorem quotientMeasure_restrict_compactSlice (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η] [IsInvInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (a : G) :
    (quotientMeasure H K μ η).restrict (leftProjection H '' compactSlice K a) =
      (η (compactStabilizer H K a))⁻¹ • ((μ.restrict (compactSlice K a)).map (leftProjection H)) := by
  refine Measure.ext (fun S hS => ?_)
  let A := compactSlice K a
  let Q := leftProjection H '' A
  let d := η (compactStabilizer H K a)
  have hA : IsOpen A := isOpen_compactSlice a hKo
  have hQ : MeasurableSet Q := measurableSet_leftProjection_image_of_isOpen hA
  have hd : d⁻¹ * d = 1 := ENNReal.inv_mul_cancel (stabilizerMass_ne_zero η a hKo)
    (stabilizerMass_ne_top η a hH hKc)
  let f : G ⧸ H → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  let k := fun q => d⁻¹ * f q
  have hk : Measurable k := measurable_const.mul hf
  let t := A.indicator (fun g => k (leftProjection H g))
  have ht : Measurable t := (hk.comp (measurable_leftProjection H)).indicator hA.measurableSet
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
    _ = ∫⁻ g in A, d⁻¹ * f (leftProjection H g) ∂μ := lintegral_indicator hA.measurableSet _
    _ = _ := by
      change (∫⁻ g, d⁻¹ * (f ∘ leftProjection H) g ∂μ.restrict A) =
        (d⁻¹ • ((μ.restrict A).map (leftProjection H))) S
      calc
        _ = d⁻¹ * ∫⁻ g, (f ∘ leftProjection H) g ∂μ.restrict A :=
          lintegral_const_mul _ (hf.comp (measurable_leftProjection H))
        _ = d⁻¹ * ∫⁻ q, f q ∂(μ.restrict A).map (leftProjection H) :=
          congrArg (d⁻¹ * ·) (lintegral_map hf (measurable_leftProjection H)).symm
        _ = _ := by rw [lintegral_indicator_one hS, Measure.smul_apply, smul_eq_mul]

/-- The measure on the distinguished compact-open orbit when the original
subgroup Haar is normalized on its stabilizer. -/
theorem quotientMeasure_restrict_image (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [SigmaFinite η] [IsHaarMeasure η]
    [IsMulRightInvariant η] [IsInvInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (hη : η (K.comap H.subtype : Set H) = 1) :
    (quotientMeasure H K μ η).restrict (leftProjection H '' (K : Set G)) =
      (μ.restrict (K : Set G)).map (leftProjection H) := by
  have hA : compactSlice K (1 : G) = K := by ext; simp [compactSlice]
  have hB : compactStabilizer H K (1 : G) = (K.comap H.subtype : Set H) := by
    ext u
    change (1 : G)⁻¹ * (u : G) * 1 ∈ K ↔ (u : G) ∈ K
    simp
  simpa only [hA, hB, hη, inv_one, one_smul] using
    quotientMeasure_restrict_compactSlice μ η hH hKo hKc 1



end

end TruthMines.Core.MeasureTheory.CompactOpenWeil
