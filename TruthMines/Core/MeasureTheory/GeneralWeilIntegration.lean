/- SPDX-License-Identifier: MIT -/
module

import TruthMines.Core.MeasureTheory.FactorizationHaar
public import TruthMines.Core.MeasureTheory.WeilIntegration
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Weil integration for closed unimodular subgroups of locally compact groups

The normalized Borel cutoff is constructed using compact exhaustion, so the
classical Weil formula (Folland, Theorem 2.51) applies also to archimedean groups. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set Topology Function
open scoped Classical ENNReal Pointwise
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
namespace TruthMines.Core.MeasureTheory.Weil

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]
variable (H : Subgroup G)

def fiberBound (C : Set G) : Set H := Subtype.val ⁻¹' (C*C⁻¹)

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem compact_fiberBound (hH : IsClosed (H : Set G)) {C : Set G}
    (hC : IsCompact C) : IsCompact (fiberBound H C) :=
  hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hC.mul hC.inv)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- All fibers of one compact set have a common upper bound on Haar mass.
No compact-open subgroup assumption is needed. -/
theorem measure_compact_fiber_le (η : Measure H) [IsMulRightInvariant η]
    {C : Set G} (g : G) :
    η {u : H | (u : G)*g ∈ C} ≤ η (fiberBound H C) := by
  let A : Set H := {u : H | (u : G)*g ∈ C}
  by_cases ha : A.Nonempty
  · obtain ⟨v,hv⟩ := ha
    have hs : A ⊆ (fun u : H => u*v⁻¹) ⁻¹' fiberBound H C := by
      intro u hu
      change (u : G)*(↑v : G)⁻¹ ∈ C*C⁻¹
      refine ⟨(u : G)*g,hu,((v : G)*g)⁻¹,Set.inv_mem_inv.2 hv,?_⟩
      group
    exact (measure_mono hs).trans (measure_preimage_mul_right η v⁻¹ _).le
  · change η A ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp ha,measure_empty]
    exact bot_le

/-- A Borel cutoff with mass exactly one on every actual fiber
of a general locally compact second-countable group quotient. -/
theorem exists_normalizedCutoff (η : Measure H) [η.IsHaarMeasure]
    [IsMulRightInvariant η] (hH : IsClosed (H : Set G)) :
    ∃ c : G → ℝ≥0∞, Measurable c ∧ ∀ g, (∫⁻ u : H,c ((u : G)*g) ∂η)=1 := by
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → G)).secondCountableTopology
  let K := CompactExhaustion.choice G
  let b (j : ℕ) : ℝ≥0∞ := max 1 (η (fiberBound H (K j)))
  have hb0 (j : ℕ) : b j ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hbt (j : ℕ) : b j ≠ ∞ :=
    (max_lt_iff.mpr ⟨ENNReal.one_lt_top,(compact_fiberBound H hH (K.isCompact j)).measure_lt_top⟩).ne
  let w (j : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^(j+1) * (b j)⁻¹
  have hw (j : ℕ) : w j ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (ENNReal.inv_ne_zero.mpr (hbt j))
  let f (g : G) : ℝ≥0∞ := ∑' j : ℕ,(K j).indicator (fun _ => w j) g
  have hf : Measurable f := Measurable.tsum fun j => measurable_const.indicator (K.isCompact j).measurableSet
  let A (g : G) : ℝ≥0∞ := ∫⁻ u : H,f ((u : G)*g) ∂η
  have hA : Measurable A := by
    have he : A = fun g => leftAverage H η f (inverseCoset H g) := by
      funext g
      exact (leftAverage_projection η hf g).symm
    rw [he]
    exact (measurable_leftAverage η hf).comp (measurable_inverseCoset H)
  have hAi (g : G) (v : H) : A ((v : G)*g)=A g := by
    unfold A
    simp_rw [← mul_assoc,← Subgroup.coe_mul]
    exact (measurePreserving_mul_right η v).lintegral_comp
      (hf.comp (measurable_subtype_coe.mul measurable_const))
  have hAb (g : G) : A g ≤ 1 := by
    unfold A f
    have hm (j : ℕ) : Measurable (fun u : H => (K j).indicator (fun _ => w j) ((u : G)*g)) :=
      (measurable_const.indicator (K.isCompact j).measurableSet).comp
        (measurable_subtype_coe.mul measurable_const)
    rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
    calc
      _ ≤ ∑' j : ℕ,(2⁻¹ : ℝ≥0∞)^(j+1) := by
        apply ENNReal.tsum_le_tsum
        intro j
        rw [show (fun u : H => (K j).indicator (fun _ => w j) ((u : G)*g)) =
          ({u : H | (u : G)*g ∈ K j}).indicator (fun _ => w j) from rfl]
        have hset : MeasurableSet {u : H | (u:G)*g ∈ K j} :=
          (K.isCompact j).measurableSet.preimage (measurable_subtype_coe.mul measurable_const)
        rw [lintegral_indicator_const hset]
        calc
          _ ≤ w j * b j := by
            gcongr
            exact (measure_compact_fiber_le H η g).trans (le_max_right _ _)
          _ = _ := by rw [show w j = _ from rfl,mul_assoc,ENNReal.inv_mul_cancel (hb0 j) (hbt j),mul_one]
      _ = 1 := by
        rw [ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hA0 (g : G) : A g ≠ 0 := by
    obtain ⟨j,hj⟩ := K.exists_mem g
    let k := j+1
    have hg : g ∈ interior (K k) := K.subset_interior_succ j hj
    let U : Set H := {u | (u : G)*g ∈ interior (K k)}
    have hU : IsOpen U := isOpen_interior.preimage (continuous_subtype_val.mul continuous_const)
    have hU1 : (1:H) ∈ U := by simpa [U] using hg
    have hμ : η U ≠ 0 := (measure_pos_of_nonempty_interior η (by
      rw [hU.interior_eq]; exact ⟨1,hU1⟩)).ne'
    have hle (u : H) : U.indicator (fun _ => w k) u ≤ f ((u : G)*g) := by
      by_cases hu : u∈U
      · rw [Set.indicator_of_mem hu]
        unfold f
        exact (show w k = (K k).indicator (fun _ => w k) ((u:G)*g) from
          (Set.indicator_of_mem (interior_subset hu) (fun _ => w k)).symm).le.trans (ENNReal.le_tsum (f:=fun j => (K j).indicator (fun _ => w j) ((u:G)*g)) k)
      · simp [Set.indicator_of_notMem hu]
    have hm := lintegral_mono (μ:=η) hle
    rw [lintegral_indicator_const hU.measurableSet] at hm
    exact (zero_lt_iff.mpr (mul_ne_zero (hw k) hμ)).trans_le hm |>.ne'
  let c (g : G) : ℝ≥0∞ := (A g)⁻¹*f g
  have hc : Measurable c := hA.inv.mul hf
  refine ⟨c,hc,?_⟩
  intro g
  change (∫⁻ u : H,(A ((u:G)*g))⁻¹*f ((u:G)*g) ∂η)=1
  simp_rw [hAi]
  have hfg : Measurable (fun u:H => f ((u:G)*g)) :=
    hf.comp (measurable_subtype_coe.mul measurable_const)
  rw [lintegral_const_mul _ hfg]
  exact ENNReal.inv_mul_cancel (hA0 g) ((hAb g).trans_lt ENNReal.one_lt_top).ne

/-- The canonical invariant measure on an actual quotient by a closed
unimodular subgroup in a locally compact second-countable group. -/
def quotientMeasureLCSC (μ : Measure G) (η : Measure H) [η.IsHaarMeasure]
    [IsMulRightInvariant η] (hH : IsClosed (H : Set G)) : Measure (G ⧸ H) :=
  (μ.withDensity (exists_normalizedCutoff H η hH).choose).map (inverseCoset H)

/-- The general Weil formula for genuine quotients, with no compact-open
assumption and no omitted archimedean factors. -/
theorem lintegral_quotientMeasureLCSC (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q,leftAverage H η f q ∂quotientMeasureLCSC H μ η hH) = ∫⁻ g,f g ∂μ := by
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → G)).secondCountableTopology
  let D : TopologicalSpace.PositiveCompacts H := Classical.arbitrary _
  let : IsInvInvariant η := TruthMines.Core.HaarFactorization.invInvariant_of_left_right η D
  exact lintegral_of_normalizedCutoff H μ η (exists_normalizedCutoff H η hH).choose_spec.1
    (exists_normalizedCutoff H η hH).choose_spec.2 hf

theorem quotientMeasureLCSC_unique (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (ν : Measure (G ⧸ H))
    (hν : ∀ {f : G → ℝ≥0∞}, Measurable f →
        (∫⁻ q, leftAverage H η f q ∂ν) = ∫⁻ g, f g ∂μ) :
    ν = quotientMeasureLCSC H μ η hH := by
  apply eq_of_weil_leftAverage μ η _ hν
    (fun hf => lintegral_quotientMeasureLCSC H μ η hH hf)
  intro f hf
  let c := (exists_normalizedCutoff H η hH).choose
  have hc := (exists_normalizedCutoff H η hH).choose_spec
  exact ⟨_, hc.1.mul (hf.comp (measurable_inverseCoset H)),
    leftAverage_mul_pullback_of_cutoff η hc.1 hc.2 hf⟩

theorem quotientMeasureLCSC_rightTranslation (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
    [η.IsHaarMeasure] [IsMulRightInvariant η] (hH : IsClosed (H : Set G)) (a : G) :
    Measure.map (a⁻¹ • ·) (quotientMeasureLCSC H μ η hH) = quotientMeasureLCSC H μ η hH := by
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → G)).secondCountableTopology
  exact rightTranslation_of_weil_leftAverage μ η _
    (fun hf => lintegral_quotientMeasureLCSC H μ η hH hf)
    (quotientMeasureLCSC_unique H μ η hH) a

/-- The general closed-subgroup construction agrees exactly with the
existing compact-open construction, in the same Haar normalization. -/
theorem quotientMeasureLCSC_eq_compactOpen (K : Subgroup G)
    (μ : Measure G) (η : Measure H) [SigmaFinite μ] [IsMulLeftInvariant μ]
    [SigmaFinite η] [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) :
    quotientMeasureLCSC H μ η hH = quotientMeasure H K μ η :=
  (quotientMeasureLCSC_unique H μ η hH _ (fun hf =>
    lintegral_quotientMeasure_leftAverage μ η hH hKo hKc hf)).symm


/-- A normalized cutoff can always be made everywhere finite without
changing the exact fiber mass. -/
theorem exists_finite_normalizedCutoff
    (η : Measure H) [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) :
    ∃ c : G → ℝ≥0∞, Measurable c ∧ (∀ x, c x < ∞) ∧
      ∀ x, (∫⁻ u : H, c (u.val*x) ∂η) = 1 := by
  obtain ⟨a,ha,ha1⟩ := exists_normalizedCutoff H η hH
  let c (x : G) := if a x = ∞ then 0 else a x
  have hc : Measurable c := Measurable.ite (measurableSet_eq_fun ha measurable_const) measurable_const ha
  refine ⟨c,hc,fun x => ?_,fun g => ?_⟩
  · by_cases hx : a x = ∞ <;> simp [c,hx,lt_top_iff_ne_top]
  · rw [← ha1 g]
    apply lintegral_congr_ae
    have hf : Measurable (fun u : H => a (u.val*g)) := ha.comp (measurable_subtype_coe.mul measurable_const)
    have hF := ae_lt_top hf (by rw [ha1]; exact ENNReal.one_ne_top)
    filter_upwards [hF] with u hu
    simp [c,hu.ne]



/-- Any measurable normalized cutoff gives the canonical Weil quotient measure. -/
theorem quotientMeasureLCSC_eq_cutoff (μ : Measure G) (η : Measure H)
    [SigmaFinite μ] [IsMulLeftInvariant μ] [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) {c : G → ℝ≥0∞} (hc : Measurable c)
    (hc₁ : ∀ x, (∫⁻ u : H, c (u.val*x) ∂η) = 1) :
    (μ.withDensity c).map (inverseCoset H) = quotientMeasureLCSC H μ η hH := by
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → G)).secondCountableTopology
  let : IsInvInvariant η := TruthMines.Core.HaarFactorization.invInvariant_of_left_right η
    (Classical.arbitrary (TopologicalSpace.PositiveCompacts H))
  exact quotientMeasureLCSC_unique H μ η hH _
    (fun hf => lintegral_of_normalizedCutoff H μ η hc hc₁ hf)


/-- Compact subsets have finite mass under the canonical Weil quotient. -/
theorem quotientMeasureLCSC_finiteOnCompacts (μ : Measure G) (η : Measure H)
    [μ.IsHaarMeasure] [η.IsHaarMeasure] [IsMulRightInvariant η]
    (hH : IsClosed (H : Set G)) [T2Space (G ⧸ H)] [BorelSpace (G ⧸ H)] :
    IsFiniteMeasureOnCompacts (quotientMeasureLCSC H μ η hH) := by
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → G)).secondCountableTopology
  constructor
  intro C hC
  obtain ⟨L,hL,hCL⟩ := exists_compact_lift H hC
  let K : TopologicalSpace.PositiveCompacts H := Classical.arbitrary _
  let B : Set G := (Subtype.val '' (K : Set H))*L
  have hB : IsCompact B := (K.isCompact.image continuous_subtype_val).mul hL
  let f : G → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB.measurableSet
  let ν := quotientMeasureLCSC H μ η hH
  have hηpos : η (K : Set H) ≠ 0 :=
    (measure_pos_of_nonempty_interior η K.interior_nonempty).ne'
  have hlb (q : G ⧸ H) : C.indicator (fun _ => η (K : Set H)) q ≤
        leftAverage H η f q := by
    by_cases hq : q ∈ C
    · obtain ⟨g,hg,rfl⟩ := hCL hq
      rw [Set.indicator_of_mem hq,leftAverage_projection η hf g]
      calc
        η (K : Set H) = ∫⁻ u : H,(K : Set H).indicator (fun _ => 1) u ∂η := by
          rw [lintegral_indicator_const K.isCompact.measurableSet,one_mul]
        _ ≤ _ := lintegral_mono fun u => by
          by_cases hu : u ∈ (K : Set H)
          · have h : (u : G)*g ∈ B := ⟨u.val, ⟨u,hu,rfl⟩,g,hg,rfl⟩
            simp [f,Set.indicator_of_mem hu,Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem hu]
    · simp [Set.indicator_of_notMem hq]
  have h := lintegral_mono (μ:=ν) hlb
  change (∫⁻ q, C.indicator (fun _ => η (K : Set H)) q ∂ν) ≤
    ∫⁻ q, leftAverage H η f q ∂quotientMeasureLCSC H μ η hH at h
  rw [lintegral_quotientMeasureLCSC H μ η hH hf,
      lintegral_indicator_const hC.measurableSet,lintegral_indicator_const hB.measurableSet,one_mul] at h
  change ν C < ∞
  by_contra hfin
  have hn : ν C = ∞ := top_unique (not_lt.mp hfin)
  rw [hn,ENNReal.mul_top hηpos] at h
  exact hB.measure_ne_top (top_unique h)


end TruthMines.Core.MeasureTheory.Weil
