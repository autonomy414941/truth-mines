module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Measure.Basic

/-!
# A strongly countably additive resolution by global Hilbert-space projections

Events are genuinely measurable sets. The scalar diagonal weights are tied to the
input vector-state measures, including the zero vector, with no projection family
assumed in advance.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution

open MeasureTheory

variable {K H : Type*} [MeasurableSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A Borel event (when the ambient measurable structure is its Borel structure). -/
abbrev Event (K : Type*) [MeasurableSpace K] := {s : Set K // MeasurableSet s}

/-- The projection attached to every event acts on the same, original Hilbert space. -/
abbrev Family (K H : Type*) [MeasurableSpace K] [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  Event K → (H →L[ℂ] H)

/-- A normalized orthogonal PVM with strong, not only weak, countable additivity.
The diagonal identity fixes each operator through its scalar spectral law. -/
structure IsResolution (μ : H → Measure K) (P : Family K H) : Prop where
  empty : P ⟨∅,MeasurableSet.empty⟩ = 0
  univ : P ⟨Set.univ,MeasurableSet.univ⟩ = 1
  selfAdjoint : ∀ b, IsSelfAdjoint (P b)
  inter : ∀ b c, P b * P c = P ⟨b.val ∩ c.val,b.property.inter c.property⟩
  iUnion : ∀ (b : ℕ → Event K), Pairwise (fun i j => Disjoint (b i).val (b j).val) →
    ∀ x : H, HasSum (fun i => P (b i) x)
      (P ⟨⋃ i, (b i).val, MeasurableSet.iUnion (fun i => (b i).property)⟩ x)
  diagonal : ∀ (x : H) (b : Event K),
    inner ℂ x (P b x) = (((μ x) b.val).toReal : ℂ)

/-- Each event operator is an orthogonal projection in Mathlib's standard sense. -/
theorem IsResolution.starProjection {μ : H → Measure K} {P : Family K H}
    (h : IsResolution μ P) (b : Event K) : IsStarProjection (P b) := by
  have same : (⟨b.val ∩ b.val,b.property.inter b.property⟩ : Event K) = b :=
    Subtype.ext (Set.inter_self _)
  exact ⟨(h.inter b b).trans (congrArg P same),h.selfAdjoint b⟩

omit [CompleteSpace H] in
/-- The scalar diagonal laws determine the operator family even before asserting
self-adjointness or finite additivity; this is complex polarization, not a new axiom. -/
theorem eq_of_diagonal (μ : H → Measure K) {P Q : Family K H}
    (p : ∀ (x : H) (b : Event K), inner ℂ x (P b x) = (((μ x) b.val).toReal : ℂ))
    (q : ∀ (x : H) (b : Event K), inner ℂ x (Q b x) = (((μ x) b.val).toReal : ℂ)) : P = Q := by
  funext b
  have h : (P b).toLinearMap = (Q b).toLinearMap := by
    apply (ext_inner_map (P b).toLinearMap (Q b).toLinearMap).mp
    intro x
    change inner ℂ (P b x) x = inner ℂ (Q b x) x
    rw [← inner_conj_symm (P b x) x, ← inner_conj_symm (Q b x) x, p x b, q x b]
  exact ContinuousLinearMap.ext (fun x => DFunLike.congr_fun h x)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.BorelResolution
