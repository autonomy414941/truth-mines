module

public import TruthMines.Results.StanleyIdeal.Spaces

/-!
# Restricting arbitrary Stanley spaces to squarefree exponents

Every space with squarefree base meets the Boolean cube in an interval.
Taking all these intervals preserves a lower bound on the number of
free variables. This is the direction of the characteristic-poset
formula needed for the upper bound.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset Core.Combinatorics

variable {W : Type} [Fintype W] [DecidableEq W] {D : Set (Finset W)}
  {P : Finset (Space W)}

/-- Remember a cube point covered by the original space as well. -/
theorem squarefree_partition_hit (h : Decomposes D P) :
    ∃ Q, Partitions D Q ∧ ∀ q ∈ Q, ∃ p ∈ P, p.free ⊆ q.2 ∧ p.contains (flag q.1) :=
  Core.Combinatorics.Decomposes.squarefree_partition_hit h

theorem squarefree_partition (h : Decomposes D P) :
    ∃ Q, Partitions D Q ∧ ∀ q ∈ Q, ∃ p ∈ P, p.free ⊆ q.2 := by
  obtain ⟨Q, hq, hl⟩ := squarefree_partition_hit h
  refine ⟨Q, hq, fun q h => ?_⟩
  obtain ⟨p, hp, he, _⟩ := hl q h
  exact ⟨p, hp, he⟩

theorem decomposable (_ : ∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D) : ∃ P, Decomposes D P :=
  Core.Combinatorics.Decomposes.of_supp D

end TruthMines.Results.StanleyIdeal
