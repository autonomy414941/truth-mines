module

public import TruthMines.Results.BinaryTuza.Contacts

/-!
# Attaching several disjoint triangles at once

Remove a single. Each proposed triangle meets the remaining regions at
just one point, its pin. Even if several pins belong to the same piece, we
gain at least two units of cut score per proposed triangle at that piece.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset Geometry Piece

variable {α ι : Type} [DecidableEq α] {n : ℕ} {M : Geometry n α} {F : Family α}
  {L : Layout M F} {s : Finset α}

/-- Disjoint triangles and their points of attachment. -/
structure Requests (M : Geometry n α) (ι : Type) where
  line : ι → Finset α
  pin : ι → α
  valid : ∀ i, M.Line (line i)
  sep : Pairwise (fun i j => Disjoint (line i) (line j))
  member : ∀ i, pin i ∈ line i

namespace Requests

variable (T : Requests M ι)

lemma different {i j : ι} (h : i ≠ j) : T.pin i ≠ T.pin j :=
  fun e => disjoint_left.mp (T.sep h) (T.member i) (e.symm ▸ T.member j)

lemma combined (I : Finset ι) : Fits M cutScore (I.biUnion T.line) (I.card * 5) := by
  have hp : (I : Set ι).PairwiseDisjoint T.line := fun _ _ _ _ he => T.sep he
  have hf := Fits.many (M := M) (p := cutScore) (f := fun _ => 5) hp
    (fun i _ => Fits.line cutScore (T.valid i))
  rwa [sum_const_nat (fun _ _ => rfl)] at hf

private lemma join_page (i : ι) (ht : M.Line s)
    (hu : ∀ x ∈ s, x ∈ T.line i → x = T.pin i) :
    Fits M cutScore (s ∪ T.line i) 7 := by
  by_cases hn : T.pin i ∈ s
  · exact Fits.attach ht (T.valid i) hn (T.member i) hu
  · have hd : Disjoint s (T.line i) :=
      disjoint_left.mpr fun x hx hx' => hn (hu x hx hx' ▸ hx)
    exact ((Fits.line cutScore ht).add (Fits.line cutScore (T.valid i)) hd).mono
      Subset.rfl (by simp [cutScore])

private lemma two_on_book {B : Book α} {r : Finset α} (hb : B.Valid M)
    (hs : B.support ⊆ r) {i j : ι} (hne : i ≠ j)
    (hi : ∀ x ∈ r, x ∈ T.line i → x = T.pin i)
    (hj : ∀ x ∈ r, x ∈ T.line j → x = T.pin j) :
    Fits M cutScore (r ∪ (T.line i ∪ T.line j)) 11 := by
  have step (u v : ι) (ne : u ≠ v) (hn : T.pin u ≠ B.base)
      (hu : ∀ x ∈ r, x ∈ T.line u → x = T.pin u)
      (hv : ∀ x ∈ r, x ∈ T.line v → x = T.pin v) :
      Fits M cutScore (r ∪ (T.line u ∪ T.line v)) 11 := by
    obtain ⟨t, ht, hsub, hnu⟩ := hb.avoid hn
    have htr := hsub.trans hs
    have hdis : Disjoint t (T.line u) :=
      disjoint_left.mpr fun x hx hx' => hnu (hu x (htr hx) hx' ▸ hx)
    have hjoin := T.join_page v ht fun x hx => hv x (htr hx)
    have h := hjoin.add (Fits.line cutScore (T.valid u))
      (disjoint_union_left.mpr ⟨hdis, T.sep ne.symm⟩)
    refine h.mono ?_ (by simp [cutScore])
    rw [union_assoc, union_comm (T.line v)]
    exact union_subset_union htr Subset.rfl
  by_cases hi' : T.pin i = B.base
  · have hj' : T.pin j ≠ B.base := fun he => T.different hne (hi'.trans he.symm)
    rw [union_comm (T.line i)]
    exact step j i hne.symm hj' hj hi
  · exact step i j hne hi' hi hj

/-- The accounting at one partner, including repeated hits. -/
lemma attach (hF : Good M F) {g : Piece α} (hg : g ∈ F) (I : Finset ι)
    (hf : ∀ i ∈ I, T.pin i ∉ L.due g)
    (hu : ∀ i ∈ I, ∀ x ∈ L.region g, x ∈ T.line i → x = T.pin i) :
    Fits M cutScore (L.region g ∪ I.biUnion T.line) (cutScore g + 2 * I.card) := by
  classical
  by_cases h : I.card = 0
  · rw [card_eq_zero.mp h, card_empty, Nat.mul_zero, add_zero]
    exact (Fits.one cutScore (hF.valid _ hg)).mono ((L.sub hg).trans subset_union_left) le_rfl
  by_cases h1 : I.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
    rw [card_singleton, singleton_biUnion]
    specialize hu i (mem_singleton_self _)
    cases g with
    | single t =>
      rw [(L.single_eq _ hg).1] at hu ⊢
      exact T.join_page _ (hF.valid _ hg) hu
    | book B =>
      obtain ⟨t, ht, hsub, hn⟩ := (L.book_eq B hg).avoid (hF.valid _ hg)
        (hf i (mem_singleton_self _))
      have hd : Disjoint t (T.line i) :=
        disjoint_left.mpr fun x hx hx' => hn (hu x (hsub hx) hx' ▸ hx)
      exact ((Fits.line cutScore ht).add (Fits.line cutScore (T.valid i)) hd).mono
        (union_subset_union hsub Subset.rfl) (by simp [cutScore])
  by_cases hk : cutScore g + 2 * I.card ≤ I.card * 5
  · exact (T.combined I).mono subset_union_right hk
  cases g with
  | single t => simp only [cutScore] at hk; omega
  | book B =>
    simp only [cutScore] at hk
    have h2 : I.card = 2 := by omega
    obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h2
    rw [h2, biUnion_insert, singleton_biUnion]
    exact T.two_on_book (hF.valid _ hg) (L.sub hg) hn (hu i (by simp)) (hu j (by simp))

/-- The region holding a pin is the only one (other than the deleted single)
that its triangle may meet. -/
structure Placement (L : Layout M F) (s : Finset α) where
  target : ι → Piece α
  lands : ∀ i, target i ∈ F.erase (single s)
  free : ∀ i, T.pin i ∉ L.fixed
  meet : ∀ i, ∀ g ∈ F.erase (single s), ∀ x ∈ L.region g, x ∈ T.line i →
    x = T.pin i ∧ g = target i

lemma gain [Fintype ι] (hF : Optimal M cutScore F) (hs : single s ∈ F)
    (P : T.Placement L s) : 2 * Fintype.card ι ≤ 5 := by
  let G := F.erase (single s)
  let fiber := fun g => univ.filter (fun i => P.target i = g)
  let r := fun g => L.region g ∪ (fiber g).biUnion T.line
  have sub : G ⊆ F := erase_subset ..
  have hd {g h : Piece α} (hg : g ∈ G) (ne : g ≠ h) :
      Disjoint (L.region g) ((fiber h).biUnion T.line) := by
    refine (disjoint_biUnion_right ..).mpr fun i hi => disjoint_left.mpr ?_
    exact fun x hx hi' => ne ((P.meet i g hg x hx hi').2.trans (mem_filter.mp hi).2)
  have sep : (G : Set (Piece α)).PairwiseDisjoint r := by
    intro g hg h hh ne
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨L.sep (sub hg) (sub hh) ne, hd hg ne⟩, disjoint_union_right.mpr
      ⟨(hd hh ne.symm).symm, ?_⟩⟩
    refine (disjoint_biUnion_left ..).mpr fun i hi => (disjoint_biUnion_right ..).mpr
      fun j hj => T.sep ?_
    rintro rfl
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have ha : ∀ g ∈ G, Fits M cutScore (r g) (cutScore g + 2 * (fiber g).card) := by
    intro g hg
    refine T.attach hF.toGood (sub hg) _ ?_ ?_
    · exact fun i _ hx => P.free i (L.mem_fixed (sub hg) hx)
    · exact fun i _ x hx hi => (P.meet i g hg x hx hi).1
  have hc : (∑ g ∈ G, (fiber g).card) = Fintype.card ι := by
    exact (card_eq_sum_card_fiberwise (s := univ) (t := G) (f := P.target)
      (fun i _ => P.lands i)).symm.trans card_univ
  have hb : (∑ g ∈ G, (cutScore g + 2 * (fiber g).card)) ≤ ∑ g ∈ F, cutScore g :=
    hF.bound (Fits.many sep ha)
  rw [sum_add_distrib, ← mul_sum, hc, ← sum_erase_add _ _ hs] at hb
  exact Nat.le_of_add_le_add_left hb

end Requests
end TruthMines.Results.BinaryTuza
