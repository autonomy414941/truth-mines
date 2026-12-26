module

public import TruthMines.Results.AmpleObstruction.Recovery

/-!
# Representation maps restricted to faces

On a fixed face, count codes whose intersection with its free directions
lies in a given shattered mask. Subtract the counts for proper submasks
to get multiplicity one. Pajor's inequality leaves no other codes.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

variable {X : Type} [DecidableEq X] [Fintype X]

def face (C : Finset (Finset X)) (u z : Finset X) :=
  C.filter fun y => uᶜ ∩ y = uᶜ ∩ z

theorem mem_face {C : Finset (Finset X)} {u z x : Finset X} :
    x ∈ face C u z ↔ x ∈ C ∧ ∀ i, i ∉ u → (i ∈ x ↔ i ∈ z) := by
  simp [face, inter_iff]

variable {C : Finset (Finset X)} {r : Finset X → Finset X}

private theorem restricted_count (h : Represents C r) (u z : Finset X)
    (s : Finset X) (hs : (face C u z).Shatters s) :
    ∑ t ∈ s.powerset, ((face C u z).filter fun x => u ∩ r x = t).card =
      s.powerset.card := by
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun x => u ∩ r x)]
  apply card_bij fun x _ => s ∩ x
  · intro x _
    exact mem_powerset.mpr inter_subset_left
  · intro x hx y hy he
    obtain ⟨hx', hxs⟩ := mem_filter.mp hx
    obtain ⟨hy', hys⟩ := mem_filter.mp hy
    obtain ⟨hxc, hxe⟩ := mem_face.mp hx'
    obtain ⟨hyc, hye⟩ := mem_face.mp hy'
    have sub {w : Finset X} (hw : u ∩ r w ∈ s.powerset) : r w ⊆ s ∪ uᶜ := by
      intro i hi
      by_cases hu : i ∈ u
      · exact mem_union_left _ (mem_powerset.mp hw (mem_inter.mpr ⟨hu, hi⟩))
      · exact mem_union_right _ (mem_compl.mpr hu)
    apply h.unique hxc hyc (sub hxs) (sub hys)
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact inter_iff.mp he i hi
    · exact (hxe i (mem_compl.mp hi)).trans (hye i (mem_compl.mp hi)).symm
  · intro t ht
    obtain ⟨y, hy, he⟩ := hs (mem_powerset.mp ht)
    obtain ⟨hyc, hye⟩ := mem_face.mp hy
    obtain ⟨x, hxc, hxr, hxy⟩ := h.recover hyc (s ∪ uᶜ)
    refine ⟨x, mem_filter.mpr ⟨mem_face.mpr ⟨hxc, ?_⟩, mem_powerset.mpr ?_⟩, ?_⟩
    · intro i hi
      exact (hxy i (mem_union_right _ (mem_compl.mpr hi))).trans (hye i hi)
    · intro i hi
      obtain ⟨hu, hr⟩ := mem_inter.mp hi
      exact (mem_union.mp (hxr hr)).resolve_right (fun hc => mem_compl.mp hc hu)
    · exact (inter_iff.mpr (fun i hi => hxy i (mem_union_left _ hi))).trans he

private theorem restricted_one (h : Represents C r) (u z : Finset X)
    (s : Finset X) (hs : (face C u z).Shatters s) :
    ((face C u z).filter fun x => u ∩ r x = s).card = 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let f := fun t => ((face C u z).filter fun x => u ∩ r x = t).card
    have hc : ∑ t ∈ s.powerset, f t = s.powerset.card := restricted_count h u z s hs
    have hm : s ∈ s.powerset := mem_powerset.mpr Subset.rfl
    have he : ∑ t ∈ s.powerset.erase s, f t = ∑ _t ∈ s.powerset.erase s, (1 : ℕ) := by
      refine sum_congr rfl ?_
      intro t ht
      obtain ⟨hne, ht'⟩ := mem_erase.mp ht
      have hts := mem_powerset.mp ht'
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hne⟩) (hs.mono_right hts)
    have h₁ := sum_erase_add _ f hm
    have h₂ := sum_erase_add _ (fun _ => (1 : ℕ)) hm
    rw [he, hc] at h₁
    rw [show ∑ _t ∈ s.powerset, (1 : ℕ) = s.powerset.card by simp] at h₂
    exact Nat.add_left_cancel (h₁.trans h₂.symm)

theorem Represents.face_bijection (h : Represents C r) (u z : Finset X) :
    Set.BijOn (fun x => u ∩ r x) (face C u z) (face C u z).shatterer := by
  let B := face C u z
  let f := fun x => u ∩ r x
  have sub : B.shatterer ⊆ B.image f := by
    intro s hs
    have hn := restricted_one h u z s (mem_shatterer.mp hs)
    obtain ⟨x, hx⟩ := card_pos.mp (hn.symm ▸ Nat.zero_lt_one :
      0 < ((face C u z).filter fun x => u ∩ r x = s).card)
    exact mem_image.mpr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have he := eq_of_subset_of_card_le sub (card_image_le.trans (card_le_card_shatterer B))
  have hi : Set.InjOn f B := card_image_iff.mp
    (le_antisymm card_image_le ((card_le_card_shatterer B).trans (card_le_card sub)))
  change Set.BijOn f B B.shatterer
  rw [he]
  exact ⟨fun x hx => mem_image.mpr ⟨x, hx, rfl⟩, hi,
    fun _ hy => mem_image.mp hy⟩

end TruthMines.Results.AmpleObstruction
