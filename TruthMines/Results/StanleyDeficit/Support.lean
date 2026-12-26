module

public import TruthMines.Results.StanleyDeficit.Spaces

/-!
# Existence of Stanley decompositions

Partition by exact support via `TruthMines.Core.Combinatorics.Decomposes.of_supp`.
-/

@[expose] public section

namespace TruthMines.Results.StanleyDeficit

open Finset Core.Combinatorics

variable {V : Type} [Fintype V] [DecidableEq V]

theorem exists_decomposition (I : Type) [Fintype I] [DecidableEq I] (K : Set (Finset V)) :
    ∃ P : Finset (Space (I × V)), Decomposition K P := by
  let D : Set (Finset (I × V)) := {s | ∀ i, prodRow s i ∈ K}
  obtain ⟨P, hp⟩ := Decomposes.of_supp D
  have eq (a : I × V → ℕ) : a ∈ suppFamily D ↔ Standard K a := by
    simp [suppFamily, D, prodRow, Standard]
  exact ⟨P, fun p hm a ha => (eq a).mp (hp.1 p hm a ha),
    fun a ha => hp.2 a ((eq a).mpr ha)⟩

end TruthMines.Results.StanleyDeficit
