module

public import TruthMines.OddTrace.GraphField

/-!
# The fraction fields of the two projections

The coordinate images generate both surface fields and the graph field as
subfields, using only the images of the rings over the constant field.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial IntermediateField Branch

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem closure_eq (s : Set L) (h : ∀ z : k, algebraMap k L z ∈ Subfield.closure s) :
    Subfield.closure s = (adjoin k s).toSubfield :=
  le_antisymm (Subfield.closure_le.mpr (subset_adjoin k s))
    (adjoin_le_subfield k s (Set.range_subset_iff.mpr h) Subfield.subset_closure)

variable {P : k[X]} {σ τ : k} {t : L}
  (a : Point P σ (AdjoinSimple.gen k t) L) (b : Point P τ (AdjoinSimple.gen k t) L)

theorem surface_closure :
    Subfield.closure (Set.range (value a)) = (sheet k⟮t⟯ a).toSubfield := by
  rw [base_equals]
  apply closure_eq
  intro z
  exact Subfield.subset_closure ⟨algebraMap k _ z,(value a).commutes z⟩

theorem range_base :
    (algebraMap (sheet k⟮t⟯ a) L).fieldRange = (sheet k⟮t⟯ a).toSubfield := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact w.prop
  · intro hz
    exact ⟨⟨z,hz⟩,rfl⟩

theorem closure_left :
    Subfield.closure (Set.range (pair a b)) =
      ((sheet k⟮t⟯ a)⟮b.x,b.y⟯).toSubfield := by
  rw [← at_left]
  apply closure_eq
  have he : Set.range (value a) ⊆ Set.range (pair a b) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨left P σ τ w,pair_left a b w⟩
  have h := Subfield.closure_mono he
  rw [surface_closure] at h
  exact fun z => h z.prop

theorem closure_right :
    Subfield.closure (Set.range (pair a b)) =
      ((sheet k⟮t⟯ b)⟮a.x,a.y⟯).toSubfield := by
  rw [← at_right]
  apply closure_eq
  have he : Set.range (value b) ⊆ Set.range (pair a b) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨right P σ τ w,pair_right a b w⟩
  have h := Subfield.closure_mono he
  rw [surface_closure] at h
  exact fun z => h z.prop

end Graph

end Twist

end

end TruthMines.OddTrace
