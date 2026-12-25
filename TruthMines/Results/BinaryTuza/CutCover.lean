module

public import TruthMines.Results.BinaryTuza.Repairs
public import TruthMines.Results.BinaryTuza.LinearCut

/-!
# The cut cover

Pay all used elements of bit zero and the compulsory spines of bit one.
At a single we also pay the chosen tips of bit zero and the chosen elements
of the single of bit one. Each single contributes at most five entries to
the two lists together. Either kind of book contributes six.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset Geometry Piece Cut

variable {α : Type} [DecidableEq α] {n : ℕ} {M : Geometry n α} {F : Family α}

lemma Region.cost {B : Book α} {r d : Finset α} (h : Region M B r d) (hb : B.Valid M) :
    r.card + d.card = 6 := by
  cases h with
  | plain => rw [hb.card, card_singleton]
  | extended z hz =>
    rw [card_insert_of_notMem (hb.closer_outside hz), hb.card, card_empty]

namespace Layout

variable (L : Layout M F)

private lemma local_lists [Fintype α] (hF : Optimal M cutScore F) (g : Piece α) (hg : g ∈ F) :
    ∃ a b : Finset α, L.region g ⊆ a ∧ L.due g ⊆ b ∧
      a.card + b.card ≤ 1 + detScore g ∧
      ∀ s, g = single s → ∀ x ∈ s, ∀ z, L.Contact x z → x ∈ b ∨ z ∈ a := by
  cases g with
  | single s =>
    have hl : M.Line s := hF.valid _ hg
    obtain ⟨a, b, hk, hr⟩ := L.repairs hF hg
    rw [(L.single_eq _ hg).1, (L.single_eq _ hg).2]
    refine ⟨s ∪ b, a, subset_union_left, empty_subset _, ?_, ?_⟩
    · have h := card_union_le s b
      rw [hl.card] at h
      simp only [detScore]
      omega
    · rintro t he x hx z hz
      cases he
      exact (hr x hx z hz).imp_right (mem_union_right _)
  | book B =>
    refine ⟨_, _, Subset.rfl, Subset.rfl, ?_, ?_⟩
    · rw [(L.book_eq B hg).cost (hF.valid _ hg)]
      exact le_rfl
    · intro s he
      cases he

lemma lists [Fintype α] (hF : Optimal M cutScore F) :
    ∃ A B : Finset α, L.used ⊆ A ∧ L.fixed ⊆ B ∧
      A.card + B.card ≤ F.card + (∑ g ∈ F, detScore g) ∧
      ∀ s, single s ∈ F → ∀ x ∈ s, ∀ z, L.Contact x z → x ∈ B ∨ z ∈ A := by
  choose! a b ha hb hk hr using L.local_lists hF
  refine ⟨F.biUnion a, F.biUnion b, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨g, hg, hx⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨g, hg, ha g hg hx⟩
  · intro i hi
    obtain ⟨g, hg, hx⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨g, hg, hb g hg hx⟩
  · apply (Nat.add_le_add card_biUnion_le card_biUnion_le).trans
    rw [← sum_add_distrib]
    apply (sum_le_sum hk).trans
    rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), mul_one]
  · intro s hs x hx z hz
    exact (hr _ hs _ rfl x hx z hz).imp (fun h => mem_biUnion.mpr ⟨_, hs, h⟩)
      (fun h => mem_biUnion.mpr ⟨_, hs, h⟩)

lemma payment_covers (hF : Optimal M cutScore F) (A B : Finset α)
    (ha : L.used ⊆ A) (hb : L.fixed ⊆ B)
    (hr : ∀ s, single s ∈ F → ∀ x ∈ s, ∀ z, L.Contact x z → x ∈ B ∨ z ∈ A)
    (f : Point n) : M.Covers (payment M A B f) := by
  intro t ht hd
  have ha' (x : α) (hx : x ∈ t) (h : bit f (M.col x) = 0) : x ∉ A :=
    fun e => disjoint_left.mp hd hx (mem_union_left _ (mem_filter.mpr ⟨e, h⟩))
  have hb' (x : α) (hx : x ∈ t) (h : x ∈ L.used) : x ∉ B := by
    have hc : bit f (M.col x) ≠ 0 := fun h0 => ha' x hx h0 (ha h)
    have h1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hc
    exact fun e => disjoint_left.mp hd hx (mem_union_right _ (mem_filter.mpr ⟨e, h1⟩))
  have free (x : α) (hx : x ∈ t) : x ∉ L.fixed := by
    intro he
    obtain ⟨g, hg, hh⟩ := mem_biUnion.mp he
    exact hb' _ hx (L.mem_used hg (L.due_sub hg hh)) (hb (L.mem_fixed hg hh))
  have miss (x y z : α) (h : M.Triple x y z) (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t)
      (he : bit f (M.col z) = 0) : False := by
    have hz' : z ∉ L.used := fun he' => ha' _ hz he (ha he')
    have hxu : x ∈ L.used := by_contra fun hn => L.no_two_loose hF h.swap (free y hy) hn hz'
    have hyu : y ∈ L.used := by_contra fun hn => L.no_two_loose hF h (free x hx) hn hz'
    obtain ⟨s, hs, hs'⟩ := L.meets_single hF h hz' (free x hx) (free y hy)
    rcases hs' with hx' | hy'
    · exact (hr s hs x hx' z ⟨hz', y, hyu, free y hy, h⟩).elim (hb' _ hx hxu) (ha' _ hz he)
    · exact (hr s hs y hy' z ⟨hz', x, hxu, free x hx, h.swap⟩).elim (hb' _ hy hyu) (ha' _ hz he)
  obtain ⟨x, y, z, h, rfl⟩ := ht
  rcases even h f with e | e | e
  · exact miss _ _ _ h.rot (by simp) (by simp) (by simp) e
  · exact miss _ _ _ h.flip (by simp) (by simp) (by simp) e
  · exact miss _ _ _ h (by simp) (by simp) (by simp) e

lemma cover [Fintype α] (hF : Optimal M cutScore F) :
    ∃ C, M.Covers C ∧ 2 * C.card ≤ F.card + (∑ g ∈ F, detScore g) := by
  obtain ⟨L⟩ := exists_layout hF
  obtain ⟨A, B, ha, hb, hk, hr⟩ := L.lists hF
  obtain ⟨f, hf⟩ := Cut.average M A B
  exact ⟨_, L.payment_covers hF _ _ ha hb hr f, hf.trans hk⟩

end Layout
end TruthMines.Results.BinaryTuza
