/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.NormOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.AdelicUnimodular
public import TruthMines.Core.MeasureTheory.DiscreteQuotient
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # The invariant measure of the norm-one automorphic quotient -/
@[expose] public section
set_option autoImplicit false
noncomputable section

open NumberField Matrix Set Topology MeasureTheory Measure
open scoped NNReal ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K]

/-- The rational matrix group embeds faithfully in the actual norm-one
adelic group. Shared by the discrete automorphic quotient constructions. -/
theorem rationalNormOneGL_injective {E : Type*} [Field E] [NumberField E] (n : ℕ) :
    Function.Injective (rationalNormOneGL n E) :=
  fun _ _ h => rationalGL_injective n E (congrArg Subtype.val h)

instance normOneRationalDiscrete (n : ℕ) : DiscreteTopology (rationalNormOneGL n K).range := by
  let f : (rationalNormOneGL n K).range → (rationalGL n K).range := fun x =>
    ⟨x.val.val, by obtain ⟨g, hg⟩ := x.property; exact ⟨g, congrArg Subtype.val hg⟩⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hI : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (rationalGL n K).range => z.val) h
  apply discreteTopology_of_isOpen_singleton_one
  have h : f ⁻¹' {f 1} = ({1} : Set (rationalNormOneGL n K).range) := by
    ext x
    exact ⟨fun hx => hI hx, fun hx => congrArg f hx⟩
  rw [← h]
  exact (isOpen_discrete _).preimage hf

/-- The ordinary automorphic quotient with the split central real line removed.
The orientation is the same inverse-coset convention as the cyclic trace module. -/
abbrev normOneAutomorphicQuotient (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  (normOneGL n K) ⧸ (rationalNormOneGL n K).range

instance rationalNormOneClosed (n : ℕ) : IsClosed ((rationalNormOneGL n K).range : Set (normOneGL n K)) :=
  (rationalNormOneGL n K).range.isClosed_of_discreteTopology

instance normOneQuotientBorel (n : ℕ) : BorelSpace (normOneAutomorphicQuotient n K) :=
  by
    let : PolishSpace (normOneGL n K) := polish_of_lcsc_group _
    exact CosetSpace.borelSpace

/-- Counting-fiber Weil measure on the rational norm-one quotient.
Full unimodularity makes the original Haar measure itself invariant under
right translations, in the same normalization as the full rational quotient. -/
def normOneAutomorphicMeasure (n : ℕ) (μ : Measure (normOneGL n K)) :
    Measure (normOneAutomorphicQuotient n K) :=
  leftQuotientMeasure (rationalNormOneGL n K).range μ

instance rationalNormOneCountable (n : ℕ) : Countable (rationalNormOneGL n K).range := by
  let H := (rationalNormOneGL n K).range
  let : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact countable_of_Lindelof_of_discrete

open TruthMines.Core.MeasureTheory.CompactOpenWeil

theorem normOneAutomorphicMeasure_Weil (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    {f : normOneGL n K → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, leftAverage (rationalNormOneGL n K).range Measure.count f q
      ∂normOneAutomorphicMeasure n μ) = ∫⁻ g, f g ∂μ :=
  lintegral_count_leftAverage _ _ hf

/-- Every actual norm-one adelic right translation preserves the quotient measure;
the sign in the inverse-coset model is part of the statement. -/
theorem normOneAutomorphicMeasure_smul (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (g : normOneGL n K) :
    (normOneAutomorphicMeasure n μ).map (g • ·) = normOneAutomorphicMeasure n μ := by
  let H := (rationalNormOneGL n K).range
  let D := exactDomain H
  let em := MeasurableEquiv.mulRight g⁻¹
  have hm : MeasurePreserving em μ μ := measurePreserving_mul_right _ _
  have hD : IsFundamentalDomain H (em '' D) μ :=
    (isFundamentalDomain_exactDomain H μ).image_of_equiv em.toEquiv
      (hm.symm em).quasiMeasurePreserving (Equiv.refl _) (by
        intro u x
        change (u.val * x) * g⁻¹ = u.val * (x * g⁻¹)
        exact mul_assoc _ _ _)
  have hmap := em.restrict_map μ (em '' D)
  rw [hm.map_eq, preimage_image_eq _ em.injective] at hmap
  change ((μ.restrict D).map (inverseCoset H)).map (g • ·) = _
  have hg : (g • ·) ∘ inverseCoset H = inverseCoset H ∘ em := by
    funext x
    change g • inverseCoset H x = inverseCoset H (x * g⁻¹)
    rw [inverseCoset_mul, inv_inv]
  rw [Measure.map_map (measurable_const_smul g) (measurable_inverseCoset H),
    hg, ← Measure.map_map (measurable_inverseCoset H) em.measurable, ← hmap]
  exact (leftQuotientMeasure_eq_map_restrict H μ hD).symm

instance normOneAutomorphicMeasure_invariant (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    SMulInvariantMeasure (normOneGL n K) (normOneAutomorphicQuotient n K) (normOneAutomorphicMeasure n μ) :=
  ⟨fun g _ h => measure_preimage_of_map_eq_self (normOneAutomorphicMeasure_smul n μ g)
    (measurable_const_smul g).aemeasurable h.nullMeasurableSet⟩

/-- A compact set upstairs bounds the volume of its entire image downstairs,
not just the restriction to one arbitrarily selected fundamental region. -/
theorem normOneAutomorphicMeasure_image_compact_le (n : ℕ) (μ : Measure (normOneGL n K))
    [μ.IsHaarMeasure] {C : Set (normOneGL n K)} (hC : IsCompact C) :
    normOneAutomorphicMeasure n μ (inverseCoset (rationalNormOneGL n K).range '' C) ≤ μ C := by
  classical
  let H := (rationalNormOneGL n K).range
  let π := inverseCoset H
  have hπ : Continuous π := QuotientGroup.continuous_mk.comp continuous_inv
  have hD : MeasurableSet (π '' C) := (hC.image hπ).measurableSet
  let f : normOneGL n K → ℝ≥0∞ := C.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hC.measurableSet
  have hle : (π '' C).indicator (fun _ => (1 : ℝ≥0∞)) ≤ leftAverage H Measure.count f := by
    intro q
    by_cases h : q ∈ π '' C
    · rw [Set.indicator_of_mem h]
      obtain ⟨x,hx,rfl⟩ := h
      rw [show π x = inverseCoset H x from rfl, leftAverage_projection (H:=H) Measure.count hf,lintegral_count]
      have he := ENNReal.le_tsum (f := fun u : H => f ((u : normOneGL n K)*x)) (1:H)
      simpa [f,hx] using he
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  calc
    _ = ∫⁻ q, (π '' C).indicator (fun _ => (1 : ℝ≥0∞)) q ∂normOneAutomorphicMeasure n μ :=
      (lintegral_indicator_one hD).symm
    _ ≤ _ := lintegral_mono hle
    _ = ∫⁻ x, f x ∂μ := normOneAutomorphicMeasure_Weil n μ hf
    _ = _ := lintegral_indicator_one hC.measurableSet

instance normOneAutomorphicMeasure_locallyFinite (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    IsLocallyFiniteMeasure (normOneAutomorphicMeasure n μ) := by
  classical
  let H := (rationalNormOneGL n K).range
  constructor
  intro q
  obtain ⟨x,rfl⟩ := inverseCoset_surj H q
  obtain ⟨C,hC,hx⟩ := exists_compact_mem_nhds x
  have hop : IsOpenMap (inverseCoset H) := QuotientGroup.isOpenMap_coe.comp (isOpenMap_inv _)
  refine ⟨inverseCoset H '' C, hop.image_mem_nhds hx, (normOneAutomorphicMeasure_image_compact_le n μ hC).trans_lt ?_⟩
  exact hC.measure_lt_top

end TruthMines.Core.NumberTheory.Automorphic.Global
