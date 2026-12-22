/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Exact product measure in based orbit coordinates

For a measurable action and an equivariant gauge orientation, two Haar-preserving
skew products separate the normalization coordinate from any invariant observable.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge

open _root_.MeasureTheory Function Set

theorem normalization_smul_invariant {G X : Type*} [Group G] [MulAction G X]
    (a : X → G) (haEq : ∀ g x, a (g • x) = a x * g⁻¹) (g : G) (x : X) :
    a (g • x) • (g • x) = a x • x := by
  rw [haEq, smul_smul, mul_assoc, inv_mul_cancel, mul_one]

/-- The based orientation has law `ν` independently of every invariant coordinate. -/
theorem map_gaugeOrientation_invariant {G X Y : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSpace X] [MeasurableSpace Y] [MulAction G X]
    (hact : Measurable (fun p : G × X => p.1 • p.2))
    (ν : Measure G) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν] [Measure.IsInvInvariant ν]
    (μ : Measure X) [IsFiniteMeasure μ] (a : X → G) (ha : Measurable a)
    (heq : ∀ g x, a (g • x) = a x * g⁻¹)
    (hm : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (b : X → Y) (hb : Measurable b) (hinv : ∀ (g : G) x, b (g • x) = b x) :
    μ.map (fun x => (a x, b x)) = ν.prod (μ.map b) := by
  let K (x : X) := (a x, b x)
  let T₁ (p : G × X) := (p.1, p.1 • p.2)
  let T₂ (p : G × X) := (a p.2 * p.1⁻¹, p.2)
  have hK : Measurable K := ha.prodMk hb
  have hT₁ : MeasurePreserving T₁ (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hact (ae_of_all _ fun g => (hm g).map_eq)
  have hAux : MeasurePreserving (fun p : X × G => (p.1, a p.1 * p.2⁻¹))
      (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product ((ha.comp measurable_fst).mul measurable_snd.inv)
      (ae_of_all _ fun x =>
        ((measurePreserving_mul_left ν (a x)).comp (Measure.measurePreserving_inv ν)).map_eq)
  have hT₂ : MeasurePreserving T₂ (ν.prod μ) (ν.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := ν)).comp
      (hAux.comp (Measure.measurePreserving_swap (μ := ν) (ν := μ)))
  have hEq : (K ∘ Prod.snd) ∘ T₁ = (Prod.map id b) ∘ T₂ := by
    funext p
    rcases p with ⟨g, x⟩
    change (a (g • x), b (g • x)) = (a x * g⁻¹, b x)
    rw [heq, hinv]
  have hprod := (MeasurePreserving.id ν).prod (⟨hb, rfl⟩ : MeasurePreserving b μ (μ.map b))
  calc
    μ.map K = (ν.prod μ).map (K ∘ Prod.snd) := by
      rw [← Measure.map_map hK measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    _ = (ν.prod μ).map ((K ∘ Prod.snd) ∘ T₁) := by
      rw [← Measure.map_map (hK.comp measurable_snd) hT₁.measurable, hT₁.map_eq]
    _ = (ν.prod μ).map ((Prod.map id b) ∘ T₂) :=
      congrArg (fun k : G × X → G × Y => (ν.prod μ).map k) hEq
    _ = (ν.prod μ).map (Prod.map id b) := by
      rw [← Measure.map_map hprod.measurable hT₂.measurable, hT₂.map_eq]
    _ = ν.prod (μ.map b) := hprod.map_eq

/-- The ambient-field form of the orbit product law. Use
`measurePreserving_gaugeOrbitHomeomorph` for the actual identity subtype. -/
theorem map_gaugeCoordinate_and_section {G X : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSpace X] [MulAction G X] (hact : Measurable (fun p : G × X => p.1 • p.2))
    (ν : Measure G) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν] [Measure.IsInvInvariant ν]
    (μ : Measure X) [IsFiniteMeasure μ] (a : X → G) (ha : Measurable a)
    (heq : ∀ g x, a (g • x) = a x * g⁻¹)
    (hm : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    μ.map (fun x => (a x, a x • x)) = ν.prod (μ.map (fun x => a x • x)) :=
  map_gaugeOrientation_invariant hact ν μ a ha heq hm
    (fun x => a x • x) (hact.comp (ha.prodMk measurable_id)) (normalization_smul_invariant a heq)

section Topology

variable {G X : Type*} [Group G] [MulAction G X]
variable [TopologicalSpace G] [TopologicalSpace X]

abbrev GaugeSlice (a : X → G) := {x : X // a x = 1}

def normalForm (a : X → G) (haEq : ∀ g x, a (g • x) = a x * g⁻¹) (x : X) :
    GaugeSlice a :=
  ⟨a x • x, by rw [haEq, mul_inv_cancel]⟩

theorem continuous_normalForm (a : X → G) (ha : Continuous a)
    (hact : Continuous (fun p : G × X => p.1 • p.2))
    (haEq : ∀ g x, a (g • x) = a x * g⁻¹) : Continuous (normalForm a haEq) :=
  (hact.comp (ha.prodMk continuous_id)).subtype_mk _

omit [TopologicalSpace G] [TopologicalSpace X] in
theorem normalForm_smul (a : X → G) (haEq : ∀ g x, a (g • x) = a x * g⁻¹)
    (g : G) (x : X) : normalForm a haEq (g • x) = normalForm a haEq x :=
  Subtype.ext (normalization_smul_invariant a haEq g x)

/-- Based orbit coordinates, with a true identity level set and inverse
`(g,v) ↦ g⁻¹ • v`. -/
def gaugeOrbitHomeomorph [ContinuousInv G] (a : X → G) (ha : Continuous a)
    (hact : Continuous (fun p : G × X => p.1 • p.2))
    (heq : ∀ g x, a (g • x) = a x * g⁻¹) :
    X ≃ₜ G × GaugeSlice a where
  toFun x := (a x, normalForm a heq x)
  invFun p := p.1⁻¹ • p.2.1
  left_inv x := by
    change (a x)⁻¹ • (a x • x) = x
    rw [smul_smul, inv_mul_cancel, one_smul]
  right_inv p := by
    have h : a (p.1⁻¹ • p.2.val) = p.1 := by
      rw [heq, p.2.property, inv_inv, one_mul]
    apply Prod.ext h
    apply Subtype.ext
    change a (p.1⁻¹ • p.2.val) • (p.1⁻¹ • p.2.val) = p.2.val
    rw [h, smul_smul, mul_inv_cancel, one_smul]
  continuous_toFun := ha.prodMk (continuous_normalForm a ha hact heq)
  continuous_invFun := hact.comp
    (continuous_fst.inv.prodMk (continuous_subtype_val.comp continuous_snd))

/-- Switching between two based gauge slices is a homeomorphism. -/
def gaugeSliceHomeomorph (a b : X → G) (ha : Continuous a) (hb : Continuous b)
    (hact : Continuous (fun p : G × X => p.1 • p.2))
    (haEq : ∀ g x, a (g • x) = a x * g⁻¹)
    (hbEq : ∀ g x, b (g • x) = b x * g⁻¹) :
    GaugeSlice a ≃ₜ GaugeSlice b where
  toFun x := normalForm b hbEq x.val
  invFun x := normalForm a haEq x.val
  left_inv x := by
    apply Subtype.ext
    change a (b x.val • x.val) • (b x.val • x.val) = x.val
    rw [normalization_smul_invariant a haEq, x.property, one_smul]
  right_inv x := by
    apply Subtype.ext
    change b (a x.val • x.val) • (a x.val • x.val) = x.val
    rw [normalization_smul_invariant b hbEq, x.property, one_smul]
  continuous_toFun := (continuous_normalForm b hb hact hbEq).comp continuous_subtype_val
  continuous_invFun := (continuous_normalForm a ha hact haEq).comp continuous_subtype_val

variable [SecondCountableTopology G] [SecondCountableTopology X]
variable [MeasurableSpace G] [MeasurableSpace X] [BorelSpace G] [BorelSpace X]

theorem measurePreserving_gaugeOrbitHomeomorph [ContinuousInv G] [MeasurableMul₂ G]
    (a : X → G) (ha : Continuous a) (hact : Continuous (fun p : G × X => p.1 • p.2))
    (heq : ∀ g x, a (g • x) = a x * g⁻¹)
    (ν : Measure G) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν]
    [Measure.IsInvInvariant ν] (μ : Measure X) [IsFiniteMeasure μ]
    (hm : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    MeasurePreserving (gaugeOrbitHomeomorph a ha hact heq) μ
      (ν.prod (μ.map (normalForm a heq))) := by
  refine ⟨(gaugeOrbitHomeomorph a ha hact heq).continuous.measurable, ?_⟩
  exact map_gaugeOrientation_invariant hact.measurable ν μ a ha.measurable heq hm
    (normalForm a heq) (continuous_normalForm a ha hact heq).measurable
    (normalForm_smul a heq)

omit [SecondCountableTopology G] [SecondCountableTopology X] [MeasurableSpace G] [BorelSpace G] in
theorem measurePreserving_gaugeSliceHomeomorph
    (a b : X → G) (ha : Continuous a) (hb : Continuous b)
    (hact : Continuous (fun p : G × X => p.1 • p.2))
    (haEq : ∀ g x, a (g • x) = a x * g⁻¹)
    (hbEq : ∀ g x, b (g • x) = b x * g⁻¹) (μ : Measure X) :
    MeasurePreserving (gaugeSliceHomeomorph a b ha hb hact haEq hbEq)
      (μ.map (normalForm a haEq)) (μ.map (normalForm b hbEq)) := by
  let e := gaugeSliceHomeomorph a b ha hb hact haEq hbEq
  have he : Measurable e := e.continuous.measurable
  have hcomp : e ∘ normalForm a haEq = normalForm b hbEq :=
    funext fun x => normalForm_smul b hbEq (a x) x
  refine ⟨he, ?_⟩
  change (μ.map (normalForm a haEq)).map e = _
  rw [Measure.map_map he (continuous_normalForm a ha hact haEq).measurable, hcomp]

end Topology

end TruthMines.Core.MeasureTheory.GaugeTheory.BlockAxialGauge
