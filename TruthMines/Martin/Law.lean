module

public import TruthMines.Martin.Events
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Uniform bits as normalized Haar measure and affine changes of variables -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


section Law

variable (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

def uniform : Measure G :=
  Measure.addHaarMeasure ⟨⟨univ,isCompact_univ⟩,by simp⟩

instance : IsProbabilityMeasure (uniform G) :=
  ⟨Measure.addHaarMeasure_self (K₀:=⟨⟨univ,isCompact_univ⟩,by simp⟩)⟩

instance : Measure.IsAddHaarMeasure (uniform G) := by unfold uniform; infer_instance

end Law

abbrev fair := uniform X
abbrev Params := Stream × Stream
abbrev coins := uniform Stream
abbrev noise := coins.prod coins
abbrev independent := fair.prod fair

variable {A D : Type} [MeasurableSpace A] [MeasurableSpace D]
  [AddCommGroup A] [MeasurableAdd₂ A] [AddCommGroup D] [MeasurableAdd₂ D]
  {μ : Measure A} {ν : Measure D} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [μ.IsAddRightInvariant] [ν.IsAddRightInvariant]

/-- Every translation of the range can be implemented by a translation of the
source. Comparing the two orders of integration proves preservation of law. -/
theorem affine_law {f : A → D} (hm : Measurable f)
    (ht : ∀ b : D, ∃ a : A, ∀ x, f (x+a) = f x + b) :
    MeasurePreserving f μ ν := by
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  let U := (fun z : A × D => f z.1 + z.2) ⁻¹' s
  have hu : MeasurableSet U := ((hm.comp measurable_fst).add measurable_snd) hs
  have h₁ (x : A) : ν (Prod.mk x ⁻¹' U) = ν s := by
    change ν ((fun b => f x + b) ⁻¹' s) = _
    simp_rw [add_comm (f x)]
    exact measure_preimage_add_right _ _ _
  have h₂ (b : D) : μ ((fun x => (x,b)) ⁻¹' U) = μ (f ⁻¹' s) := by
    obtain ⟨a,ha⟩ := ht b
    change μ ((fun x => f x + b) ⁻¹' s) = _
    simp_rw [← ha]
    exact measure_preimage_add_right μ a (f ⁻¹' s)
  have he := (Measure.prod_apply_symm (μ:=μ) (ν:=ν) hu).symm.trans (Measure.prod_apply hu)
  simpa [h₁,h₂] using he

/-- Translations in a positive measure set already suffice for absolute
continuity. This works even if the image is only an open coset. -/
theorem affine_ae {f : A → D} (hm : Measurable f)
    {U : Set D} (hu : ν U ≠ 0) (ht : ∀ b ∈ U, ∃ a : A, ∀ x, f (x+a) = f x + b)
    {s : Set D} (hs : MeasurableSet s) (h : ∀ᵐ d ∂ν, d ∈ s) :
    ∀ᵐ x ∂μ, f x ∈ s := by
  have hh : ∀ᵐ b ∂ν, ∀ᵐ x ∂μ, f x + b ∈ s := by
    apply (Measure.ae_ae_comm (p:=fun x b => f x + b ∈ s)
      (((hm.comp measurable_fst).add measurable_snd) hs)).mp
    refine Eventually.of_forall fun x => ?_
    simp_rw [add_comm (f x)]
    exact (measurePreserving_add_right ν (f x)).quasiMeasurePreserving.ae h
  obtain ⟨b,hb,hb'⟩ : ∃ b ∈ U, ∀ᵐ x ∂μ, f x + b ∈ s := by
    by_contra hne
    exact hu (measure_mono_null (fun b hb he => hne ⟨b,hb,he⟩) (ae_iff.mp hh))
  obtain ⟨a,ha⟩ := ht b hb
  simp_rw [← ha] at hb'
  simpa using (measurePreserving_add_right μ (-a)).quasiMeasurePreserving.ae hb'

theorem prod_invariant (μ : Measure A) (ν : Measure D) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [μ.IsAddRightInvariant] [ν.IsAddRightInvariant] :
    (μ.prod ν).IsAddRightInvariant :=
  ⟨fun p => ((measurePreserving_add_right μ p.1).prod
    (measurePreserving_add_right ν p.2)).map_eq⟩

end TruthMines.Martin
