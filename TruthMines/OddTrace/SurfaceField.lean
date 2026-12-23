module

public import TruthMines.OddTrace.Coordinate

/-!
# The surface function fields inside a common overfield

The field generated over the constant field by the image of the
whole coordinate ring is exactly the iterated field of the parameter,
the abscissa and the ordinate.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial IntermediateField Branch

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k L] [Algebra k F] [Algebra F L] [IsScalarTower k F L]
  {P : k[X]} {σ : k} {s : F}

omit [Algebra k L] [IsScalarTower k F L] in
theorem sheet_le (a : Point P σ s L) {W : Subfield L}
    (hF : ∀ z : F, algebraMap F L z ∈ W) (hx : a.x ∈ W) (hy : a.y ∈ W) :
    (sheet F a).toSubfield ≤ W := by
  have h₁ : (F⟮a.x⟯).toSubfield ≤ W :=
    adjoin_le_subfield _ _ (Set.range_subset_iff.mpr hF) (Set.singleton_subset_iff.mpr hx)
  exact adjoin_le_subfield _ _ (Set.range_subset_iff.mpr (fun z : F⟮a.x⟯ => h₁ z.prop))
    (Set.singleton_subset_iff.mpr hy)

theorem generated_iff (a : Point P σ s L) {W : Subfield L}
    (hF : ∀ z : F, algebraMap F L z ∈ W) :
    (∀ p, value a p ∈ W) ↔ a.x ∈ W ∧ a.y ∈ W := by
  constructor
  · intro h
    rw [← (values a).2.1,← (values a).2.2]
    exact ⟨h _,h _⟩
  · rintro ⟨hx,hy⟩ p
    exact sheet_le a hF hx hy (range_mem a p)

theorem base_equals (t : L) (a : Point P σ (AdjoinSimple.gen k t) L) :
    (sheet k⟮t⟯ a).toSubfield =
      (adjoin k (Set.range (value a))).toSubfield := by
  let W := adjoin k (Set.range (value a))
  have v : ∀ p, value a p ∈ W.toSubfield :=
    fun p => subset_adjoin _ _ (Set.mem_range_self p)
  have ht : t ∈ W := by
    have he : value a ⟨C X,0⟩ = t := (values a).1
    have h := v ⟨C X,0⟩
    rw [he] at h
    exact h
  have he : k⟮t⟯ ≤ W := adjoin_simple_le_iff.mpr ht
  have f : ∀ z : k⟮t⟯, algebraMap k⟮t⟯ L z ∈ W.toSubfield := fun z => he z.prop
  obtain ⟨hx,hy⟩ := (generated_iff a f).mp v
  refine le_antisymm (sheet_le a f hx hy) ?_
  apply adjoin_le_subfield
  · apply Set.range_subset_iff.mpr
    intro z
    have h : algebraMap k L z ∈ k⟮t⟯ := IntermediateField.algebraMap_mem _ _
    have h' : algebraMap k L z ∈ k⟮t⟯⟮a.x⟯ :=
      IntermediateField.algebraMap_mem k⟮t⟯⟮a.x⟯ ⟨_,h⟩
    exact IntermediateField.algebraMap_mem (sheet k⟮t⟯ a) ⟨_,h'⟩
  · exact Set.range_subset_iff.mpr (range_mem a)

end Graph

end Twist

end

end TruthMines.OddTrace
