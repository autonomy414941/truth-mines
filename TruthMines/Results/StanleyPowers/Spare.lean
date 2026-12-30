module

public import TruthMines.Results.StanleyIdeal.Transfer

/-!
# An untouched copy of the original complex in the quotient

Every word generator contains all the copies with the spare label.
Fix every other copy to be present. No face of the original proper
complex can then contain a word generator.
-/

@[expose] public section

namespace TruthMines.Results.StanleyPowers

open TruthMines.Core.Combinatorics.BlockExpansion

open Finset StanleyIdeal Core.Combinatorics
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  {K : Set (Finset V)} [Fintype (Missing K)]

private def spare (K : Set (Finset V)) : V → Label K := fun _ => none

private theorem survives (hk : univ ∉ K) {s : Finset V} (hs : s ∈ K) :
    liftSet (spare K) s ∈ (ideal (ambient K) (generators K))ᶜ := by
  rintro (hn | ⟨p, hp, hl⟩)
  · apply hn
    change full Prod.fst (liftSet (spare K) s) ∈ K
    rwa [full_lift]
  obtain ⟨w, _, rfl⟩ := mem_image.mp hp
  have he : s = univ := by
    apply eq_univ_of_forall
    intro i
    have h : (i, none) ∈ piece w := mem_cut.mpr (by simp [label])
    simpa [spare] using hl h
  exact hk (he ▸ hs)

theorem spare_partition (hk : Complex K) (hu : univ ∉ K) {P}
    (hp : Partitions (ideal (ambient K) (generators K))ᶜ P) :
    ∃ Q, Partitions K Q ∧ ∀ q ∈ Q, ∃ p ∈ P,
      p.2.card = Fintype.card (Ground K) - Fintype.card V + q.2.card := by
  let c := cut (spare K)
  let L := liftSet (spare K)
  let q := fun p : Finset (Ground K) × Finset (Ground K) =>
    (full Prod.fst (c ∪ p.1), full Prod.fst p.2)
  let Q := {a | ∃ p ∈ P, c ⊆ p.2 ∧ q p = a}
  have lo (p) : L (q p).1 = c ∪ p.1 := lift_full subset_union_left
  have hi (p) (h : c ⊆ p.2) : L (q p).2 = p.2 := lift_full h
  have mem (p) (hc : c ⊆ p.2) (s : Finset V) :
      (q p).1 ⊆ s ∧ s ⊆ (q p).2 ↔ p.1 ⊆ L s ∧ L s ⊆ p.2 := by
    rw [← lift_subset (a := spare K), ← lift_subset (a := spare K) (s := s)]
    change L (q p).1 ⊆ L s ∧ L s ⊆ L (q p).2 ↔ _
    rw [lo, hi p hc, union_subset_iff, and_iff_right (cut_subset (spare K) s)]
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · rintro a ⟨p, h, hc, rfl⟩
    have ht : (q p).2 ∈ K := by
      by_contra hn
      exact (hp.1 _ h).2.1 (.inl hn)
    have hl := ((mem p hc (q p).2).mpr
      ⟨by rw [hi p hc]; exact (hp.1 _ h).2.2, (hi p hc).subset⟩).1
    exact ⟨hk.2 _ ht _ hl, ht, hl⟩
  · intro s hs
    obtain ⟨p, ⟨h, hl, hr⟩, uniq⟩ := hp.2 _ (survives hu hs)
    have hc := (cut_subset (spare K) s).trans hr
    refine ⟨q p, ⟨⟨p, h, hc, rfl⟩, (mem p hc s).mpr ⟨hl,hr⟩⟩, ?_⟩
    rintro a ⟨⟨z, hz, hz', rfl⟩, ha⟩
    exact congrArg q (uniq z ⟨hz, (mem z hz' s).mp ha⟩)
  rintro a ⟨p, hp, hc, rfl⟩
  exact ⟨p, hp, (congrArg Finset.card (hi p hc)).symm.trans (card_lift _ _)⟩

end TruthMines.Results.StanleyPowers
