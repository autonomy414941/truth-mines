module

public import TruthMines.Results.Martin.Events
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Uniform bits as normalized Haar measure and affine changes of variables -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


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


end TruthMines.Results.Martin
