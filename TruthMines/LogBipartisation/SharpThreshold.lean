module

public import TruthMines.LogBipartisation.Threshold
public import TruthMines.LogBipartisation.FourColors

/-!
# The sharp order for the transition from three colors to four
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.LogBipartisation

open SimpleGraph

/-- An eventual budget of ⌊log₂ n⌋ / 16384 forces three colors after
finite edge deletion. With budget 20 ⌊log₂ n⌋ there is a countable
four-colorable graph requiring four colors after any finite edge deletion.
See also `colorable_three` for the bound without any exceptional orders. -/
theorem logarithmic_threshold (V : Type*) :
    (∀ (G : SimpleGraph V) (N : ℕ),
      (∀ X : Finset V, N ≤ X.card → ∃ E : Finset (Sym2 V),
        E.card ≤ Nat.log 2 X.card / 16384 ∧
        ((G.deleteEdges (E : Set (Sym2 V))).induce (X : Set V)).Colorable 2) →
      ∃ F : Finset (Sym2 V), (G.deleteEdges (F : Set (Sym2 V))).Colorable 3) ∧
    (∃ G : SimpleGraph (ℕ × ℕ × ℕ), G.Colorable 4 ∧
      DeletionBound G (fun n => 20 * Nat.log 2 n) ∧
      ∀ F : Finset (Sym2 (ℕ × ℕ × ℕ)),
        ¬ (G.deleteEdges (F : Set (Sym2 (ℕ × ℕ × ℕ)))).Colorable 3) :=
  ⟨fun _ => eventually_colorable_three,
    Rings.exampleGraph, Rings.example_four, Rings.example_bound, Rings.example_survives⟩

end TruthMines.LogBipartisation
