module

public import TruthMines.Results.FourRendezvous.Fibers
public import TruthMines.Results.FourRendezvous.PriceControl
public import TruthMines.Results.TripleRendezvous.Solution

/-!
# Short words with marked outputs

A triple at an output excludes every fast neighbor. A double at a
member of a fast triple excludes at least one of the other members.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {T h B : ℕ} {u : List α} {v : Q → List α} {F : Finset Q} {x : Q}

lemma small_joint (hs : A.IsSynchronizing) (h : NoFour A T) (ht : time A F ≤ T) :
    F.card ≤ 3 := by
  obtain ⟨w,z,hw,hz⟩ := realize hs F
  refine le_trans (card_le_card ?_) (h w (hw.le.trans ht) z)
  exact fun q hq => mem_filter.mpr ⟨mem_univ _,hz _ hq⟩

lemma tripled_omits (h : NoFour A T) (ht : u.length+B ≤ T)
    (hx : 3 ≤ #{q | A.eval q u = x}) (y : Q) (hy : y ∈ A.mergeNeighbors B x) :
    y ∉ A.image univ u := by
  intro him
  obtain ⟨hne,w,hw,he⟩ := A.mem_mergeNeighbors.mp hy
  obtain ⟨p,hp,hp'⟩ := A.mem_image.mp him
  have hh := card_pos.mpr (show (univ.filter fun q => A.eval q u = y).Nonempty from
    ⟨p,mem_filter.mpr ⟨hp,hp'⟩⟩)
  have := (ReachablePairs.merged_fiber_count (w := u) hne he).trans
    (h (u++w) (by rw [List.length_append]; omega) _)
  omega

lemma tripled_at (hc : A.IsStronglyConnected) (hx : 3 ≤ #{q | A.eval q u = x}) (y : Q) :
    ∃ w : List α, w.length ≤ u.length + Fintype.card Q ∧ 3 ≤ #{q | A.eval q w = y} := by
  obtain ⟨w,hw,he⟩ := A.exists_word_le_pred_card hc x y
  refine ⟨u++w,by rw [List.length_append]; omega,hx.trans (card_le_card ?_)⟩
  intro q hq
  exact mem_filter.mpr ⟨mem_univ _,by rw [A.eval_append,(mem_filter.mp hq).2,he]⟩

lemma long_omissions (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) (hf : NoFour A T) (ht : h+B ≤ T)
    (hh : ∀ t : ℕ, t^2 ≤ 74^2 * Fintype.card Q^3 * (Nat.log 2 (Fintype.card Q)+1) →
      t + Fintype.card Q ≤ h) :
    ∃ u : Q → List α, Omits A h B u := by
  obtain ⟨w,z,hz,hw⟩ := triple_rendezvous_subquadratic A hs hn
  choose v hv he using tripled_at hc hz
  exact ⟨v,fun x => ⟨(hv x).trans (hh _ hw),
    tripled_omits hf ((Nat.add_le_add_right ((hv x).trans (hh _ hw)) _).trans ht) (he x)⟩⟩

def Marks (A : Automaton Q α) (v : Q → List α) :=
  ∀ x, (v x).length ≤ Fintype.card Q ∧ Doubled A (v x) x

lemma marks_exist (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 3 ≤ Fintype.card Q) : ∃ v, Marks A v := by
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u,hu,_,hu'⟩ := A.exists_word_maxCorankAtLength hs 1
  obtain ⟨p,hp⟩ := exists_doubled hs hn (by decide : 1 ≤ 1) hu'
  choose w hw he using A.exists_word_le_pred_card hc p
  refine ⟨fun x => u ++ w x, fun x => ⟨?_,?_⟩⟩
  · rw [List.length_append]; have := hw x; omega
  · simpa only [he x] using hp.append (w x)

lemma doubled_miss (hc : F.card = 3) (hx : x ∈ F) (hd : Doubled A u x)
    (hl : (A.preimage F u).card ≤ 3) : ∃ y ∈ F, y ∉ A.image univ u := by
  by_contra! h
  have he : F ⊆ (A.preimage F u).image (fun q => A.eval q u) := by
    intro y hy
    obtain ⟨p,_,hp⟩ := A.mem_image.mp (h y hy)
    exact Finset.mem_image.mpr ⟨p,A.mem_preimage.mpr (hp ▸ hy),hp⟩
  have hi := card_image_iff.mp
    (le_antisymm card_image_le ((hl.trans hc.ge).trans (card_le_card he)))
  obtain ⟨p,q,hpq,hp,hq⟩ := hd
  exact hpq (hi (A.mem_preimage.mpr (hp ▸ hx)) (A.mem_preimage.mpr (hq ▸ hx))
    (hp.trans hq.symm))

lemma Marks.miss (hv : Marks A v) (hs : A.IsSynchronizing) (hf : NoFour A T)
    (ht : time A F + Fintype.card Q ≤ T) (hc : F.card = 3) (hx : x ∈ F) :
    ∃ y ∈ F, y ∉ A.image univ (v x) :=
  doubled_miss hc hx (hv x).2 (small_joint hs hf
    ((time_pull hs _ _).trans ((Nat.add_le_add_left (hv x).1 _).trans ht)))

end TruthMines.Results.FourRendezvous.Cover
