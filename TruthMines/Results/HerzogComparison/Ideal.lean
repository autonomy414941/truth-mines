module

public import TruthMines.Results.HerzogComparison.Two
public import TruthMines.Results.HerzogComparison.Singletons
public import TruthMines.Results.StanleyIdeal.Restriction

/-!
# The upper family and its trapped copy

Begin with the ideal formed by removing every word filter from the
expanded complex. Intersect it with the condition that some full block
is outside the second simplex. In each filter this leaves precisely
the nonempty subsets of the first simplex among the ambient faces.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open TruthMines.Core.Combinatorics.BlockExpansion

open Finset StanleyIdeal
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (X Y : Finset V)
  [Fintype (Missing (two X Y))]

def upper : Set (Finset (Ground (two X Y))) :=
  {u | u ∈ ideal (ambient (two X Y)) (generators (two X Y)) ∧ ¬ full Prod.fst u ⊆ Y}

abbrev offset := Fintype.card (Ground (two X Y)) - Fintype.card V

theorem upper_closed : ∀ s ∈ upper X Y, ∀ t, s ⊆ t → t ∈ upper X Y := by
  intro s hs t h
  refine ⟨upward (ambient_complex (two_complex X Y)) hs.1 h, fun hy => hs.2 ?_⟩
  exact fun v hv => hy (mem_full.mpr fun z hz => h (mem_full.mp hv z hz))

theorem empty_out : ∅ ∉ upper X Y := by
  intro h
  exact h.2 fun v hv => (notMem_empty _ (mem_full.mp hv (v, none) rfl)).elim

variable {X Y}

theorem upper_copy (hd : Disjoint X Y) (w : Word (two X Y)) (s : Finset V)
    (hs : s ∈ two X Y) :
    liftSet (label w) s ∈ upper X Y ↔ s ∈ positive X := by
  rw [← inside_left hd]
  have hi : liftSet (label w) s ∈ ideal (ambient (two X Y)) (generators (two X Y)) :=
    .inr ⟨_, piece_generator w, cut_subset _ _⟩
  change _ ∧ ¬ full Prod.fst (liftSet (label w) s) ⊆ Y ↔ _
  rw [full_lift, and_iff_right hi, and_iff_right hs]

theorem upper_nonempty (hd : Disjoint X Y) (hx : X.Nonempty) : (upper X Y).Nonempty := by
  let w : Word (two X Y) := fun _ => none
  exact ⟨_, (upper_copy hd w X (.inl Subset.rfl)).mpr ⟨Subset.rfl,hx⟩⟩

theorem upper_short (hd : Disjoint X Y) {k : ℕ} (hx : X.card = 2 * k + 5)
    {P} (hp : Partitions (upper X Y) P) :
    ∃ p ∈ P, p.2.card ≤ offset X Y + (k + 3) := by
  have ha : positive X ⊆ two X Y := fun _ h => .inl h.1
  obtain ⟨Q, hq, sizes⟩ := restrict_subpartition (two_complex X Y) ha (fun _ h => h.1)
    (upper_copy hd) hp
  obtain ⟨q, h, hshort⟩ := singleton_bound hq hx
  obtain ⟨p, hmem, he⟩ := sizes q h
  exact ⟨p, hmem, he.trans_le (Nat.add_le_add_left hshort _)⟩

end TruthMines.Results.HerzogComparison
