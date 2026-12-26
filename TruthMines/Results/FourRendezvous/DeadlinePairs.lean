module

public import TruthMines.Results.FourRendezvous.Presence
public import TruthMines.Results.FourRendezvous.JointLevels

/-!
# A pair certifying a deadline

Given a witness to the first failure of a triple, choose a pair
capturing either all preimages or at least three. Every other
triple extending this pair with a later deadline must then differ
in the presence of the remaining vertex on the witnessing word.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {M K B : ℕ} {F : Finset Q} {x y z p : Q} {w : List α}

private lemma choose_pair (H : Finset Q) (hc : F.card = 3)
    (hs : H ⊆ A.preimage F w) (hh : #(H.image fun a => A.eval a w) ≤ 2) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ H ⊆ A.preimage {x,y} w := by
  have he : (H.image fun a => A.eval a w) ⊆ F := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    exact A.mem_preimage.mp (hs ha)
  obtain ⟨S,hS,hS',ht⟩ := exists_subsuperset_card_eq he hh (by omega)
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp ht
  exact ⟨x,hS' (by simp),y,hS' (by simp),hne,
    fun a ha => A.mem_preimage.mpr (hS (Finset.mem_image_of_mem _ ha))⟩

lemma witness_pair (hc : F.card = 3) (hb : Bad A M (A.preimage F w)) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ (3 ≤ (A.preimage {x,y} w).card ∨
      A.preimage F w ⊆ A.preimage {x,y} w) := by
  rcases hb with hl|⟨hl,_⟩
  · have him : (Finset.image (fun a => A.eval a w) (A.preimage F w)) ⊆ F := by
      intro q hq
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
      exact A.mem_preimage.mp ha
    obtain ⟨a,ha,b,hb,hne,he⟩ := exists_ne_map_eq_of_card_image_lt
      ((card_le_card him).trans_lt (hc ▸ hl))
    obtain ⟨S,hsub,hS,hS'⟩ := exists_subsuperset_card_eq
      (show ({a,b} : Finset Q) ⊆ A.preimage F w by simp [insert_subset_iff,ha,hb])
      (show ({a,b} : Finset Q).card ≤ 3 by rw [card_pair hne]; omega) hl.le
    have hh : #(S.image fun q => A.eval q w) ≤ 2 := by
      by_contra! h
      have hi := card_image_iff.mp
        (le_antisymm card_image_le (hS'.le.trans (show 3 ≤ _ from h)))
      exact hne (hi (hsub (by simp)) (hsub (by simp)) he)
    obtain ⟨x,hx,y,hy,hxy,ht⟩ := choose_pair S hc hS hh
    exact ⟨_,hx,_,hy,hxy,.inl (hS'.ge.trans (card_le_card ht))⟩
  · obtain ⟨x,hx,y,hy,hxy,ht⟩ := choose_pair _ hc (Subset.refl (A.preimage F w))
      (card_image_le.trans hl)
    exact ⟨_,hx,_,hy,hxy,.inr ht⟩

lemma separated (hzx : z ≠ x) (hzy : z ≠ y) (hpx : p ≠ x) (hpy : p ≠ y)
    (hb : Bad A M (A.preimage {x,y,z} w))
    (hl : w.length < due A M {x,y,p})
    (hh : 3 ≤ (A.preimage {x,y} w).card ∨
      A.preimage {x,y,z} w ⊆ A.preimage {x,y} w) :
    ¬ (z ∈ A.image univ w ↔ p ∈ A.image univ w) := by
  intro he
  by_cases hz : z ∈ A.image univ w
  · rcases hh with h|h
    · exact hl.not_ge (due_le (.inl (h.trans_lt (pull_triple_lt (he.mp hz) hpx hpy))))
    · exact (pull_triple_lt hz hzx hzy).not_ge (card_le_card h)
  · apply hl.not_ge
    apply due_le
    rw [pull_triple_eq (mt he.mpr hz), ← pull_triple_eq hz]
    exact hb

noncomputable def lastDue (A : Automaton Q α) (M K : ℕ) (x y : Q) :=
  (univ.filter fun p => p ≠ x ∧ p ≠ y ∧ far A {x,y,p} ≤ K).sup (fun p => due A M {x,y,p})

lemma deadline_pair (hs : A.IsSynchronizing) (hn : 4 ≤ Fintype.card Q)
    (hM : K+B ≤ M) (hc : F.card = 3) (hk : far A F ≤ K) (hd : due A M F < B)
    (he : due A M F ∉ splits A B) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ due A M F = lastDue A M K x y := by
  obtain ⟨w,hw,hb⟩ := witness hs hn M F
  obtain ⟨x,hx,y,hy,hxy,hh⟩ := witness_pair hc hb
  obtain ⟨z,_,hzx,hzy,rfl⟩ := third_point hc hx hy hxy
  refine ⟨x,hx,y,hy,hxy,le_antisymm ?_ ?_⟩
  · exact le_sup (f := fun p => due A M {x,y,p}) (mem_filter.mpr ⟨mem_univ _,hzx,hzy,hk⟩)
  by_contra! h
  obtain ⟨p,hp,hl⟩ := Finset.lt_sup_iff.mp h
  obtain ⟨hpx,hpy,hfar⟩ := (mem_filter.mp hp).2
  apply he
  refine splits_of_separation hd ?_ hw (separated hzx hzy hpx hpy hb (hw.trans_lt hl) hh)
  intro r hr
  exact ⟨present_together hs hzx hzy (by omega) hr (hr.trans hl),
    present_together hs hpx hpy (by omega) (hr.trans hl) hr⟩

end TruthMines.Results.FourRendezvous.Cover
