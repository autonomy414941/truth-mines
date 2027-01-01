module

public import TruthMines.Results.StanleyIdeal.Trapped

/-!
# Pulling a partition back to the original complex

For the word found by counting, the entire interval covering any
lifted face comes from an interval of original faces. This also
works for a prescribed subfamily of faces in every filter. The size of
the upper endpoint drops by exactly the number of extra variables.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open TruthMines.Core.Combinatorics.BlockExpansion

open Finset

open Core.Combinatorics
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  {K : Set (Finset V)} [Fintype (Missing K)]
  {P : Set (Finset (Ground K) × Finset (Ground K))}

theorem restrict_subpartition (hk : Complex K) {A : Set (Finset V)} (ha : A ⊆ K)
    {D : Set (Finset (Ground K))} (hd : D ⊆ ideal (ambient K) (generators K))
    (copies : ∀ (w : Word K) (s : Finset V), s ∈ K → (liftSet (label w) s ∈ D ↔ s ∈ A))
    (hp : Partitions D P) :
    ∃ Q, Partitions A Q ∧ ∀ q ∈ Q, ∃ p ∈ P,
      p.2.card = Fintype.card (Ground K) - Fintype.card V + q.2.card := by
  obtain ⟨w, hw⟩ := trapped_on hk hp
  let L := liftSet (label w)
  let pair := fun q : Finset V × Finset V => (L q.1, L q.2)
  let Q := {q : Finset V × Finset V | q.1 ∈ A ∧ q.2 ∈ A ∧ pair q ∈ P}
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · intro q hq
    exact ⟨hq.1, hq.2.1, lift_subset.mp (hp.1 _ hq.2.2).2.2⟩
  · intro s hs
    have hu : L s ∈ D := (copies w s (ha hs)).mpr hs
    obtain ⟨p, ⟨h, hl, hr⟩, uniq⟩ := hp.2 _ hu
    obtain ⟨h₁, h₂⟩ := below_piece_of_mem hk (ha hs) (hd (hp.1 _ h).1) hl
    have h₃ := hw _ h h₁ h₂
    let q := (full Prod.fst p.1, full Prod.fst p.2)
    have hleft : L q.1 = p.1 := lift_full h₂
    have hright : L q.2 = p.2 := lift_full (h₂.trans (hp.1 _ h).2.2)
    have he : pair q = p := Prod.ext hleft hright
    have hl' : q.1 ∈ A := (copies w q.1 h₁).mp (show L q.1 ∈ D by rw [hleft]; exact (hp.1 _ h).1)
    have hr' : q.2 ∈ A := (copies w q.2 h₃).mp (show L q.2 ∈ D by rw [hright]; exact (hp.1 _ h).2.1)
    refine ⟨q, ⟨⟨hl', hr', he.symm ▸ h⟩, ?_, ?_⟩, ?_⟩
    · exact lift_subset.mp (show L q.1 ⊆ L s by rwa [hleft])
    · exact lift_subset.mp (show L s ⊆ L q.2 by rwa [hright])
    rintro u ⟨hu, hlu, hru⟩
    have eq := uniq (pair u) ⟨hu.2.2, lift_subset.mpr hlu, lift_subset.mpr hru⟩
    have h₄ : L u.1 = L q.1 := (congrArg Prod.fst eq).trans hleft.symm
    have h₅ : L u.2 = L q.2 := (congrArg Prod.snd eq).trans hright.symm
    exact Prod.ext (Finset.Subset.antisymm (lift_subset.mp h₄.subset)
      (lift_subset.mp h₄.symm.subset)) (Finset.Subset.antisymm (lift_subset.mp h₅.subset)
      (lift_subset.mp h₅.symm.subset))
  exact fun q hq => ⟨pair q, hq.2.2, card_lift _ _⟩

theorem restrict_partition (hk : Complex K) (hp : Partitions (ideal (ambient K) (generators K)) P) :
    ∃ Q, Partitions K Q ∧ ∀ q ∈ Q, ∃ p ∈ P,
      p.2.card = Fintype.card (Ground K) - Fintype.card V + q.2.card :=
  restrict_subpartition hk Set.Subset.rfl Set.Subset.rfl
    (fun w _ hs => ⟨fun _ => hs, fun _ => .inr ⟨piece w, piece_generator w, cut_subset _ _⟩⟩) hp

end TruthMines.Results.StanleyIdeal
