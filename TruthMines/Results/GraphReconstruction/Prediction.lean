module

public import TruthMines.Results.GraphReconstruction.Motion
public import TruthMines.Results.GraphReconstruction.Overlap

/-!
# Predicting a rectangle of the adjacency matrix

When a single isomorphism of large induced subgraphs moves many points,
apply it to both coordinates. Otherwise accumulate the moved sets of
several isomorphisms. Each row then has its own comparison, and at most
two exceptions on columns outside the union of the moved sets.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {U W S : Finset V}

/-- Where an adjacency entry differs from its proposed value. -/
def faults (G : SimpleGraph V) (U W : Finset V) (g h : V → V) : Finset (V × V) :=
  (U ×ˢ W).filter fun t => ¬(G.Adj t.1 t.2 ↔ G.Adj (g t.1) (h t.2))

/-- The two maps send every tested position off the rectangle, even
when pairs are unordered. They need not be injective. -/
def Predicts (G : SimpleGraph V) (U W : Finset V) (g h : V → V) : Prop :=
  (∀ a ∈ U, g a ∉ U) ∧ (∀ b ∈ W, h b ∉ U) ∧
    (faults G U W g h).card ≤ 2 * Fintype.card V

/-- Requirements on the location alone. -/
def Wide (U W : Finset V) : Prop :=
  Disjoint U W ∧ Fintype.card V ≤ 64 * U.card ∧ Fintype.card V ≤ 2 * W.card

private theorem thin_rows {g : V → V} (hs : Fintype.card V ≤ 8 * S.card)
    (hn : 64 ≤ Fintype.card V) (hm : ∀ a ∈ S, g a ≠ a) :
    ∃ U ⊆ S, U.card = Fintype.card V / 32 ∧ ∀ a ∈ U, g a ∉ U := by
  obtain ⟨R, hr, hc, he⟩ := Marker.thin S g
  have heq : Marker.moved S g = S := filter_true_of_mem hm
  rw [heq] at hr hc
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq
    (show Fintype.card V / 32 ≤ R.card by omega)
  exact ⟨U, hu.trans hr, hc, fun a ha hh => he _ (hu ha) (hu hh)⟩

private theorem large_motion (hn : 64 ≤ Fintype.card V) {D : Finset V} (hd : D.card ≤ 2)
    {f : Equiv.Perm V} (hf : Agree G (G.comap f) Dᶜ)
    (hs : Fintype.card V ≤ 8 * (Marker.moved Dᶜ f).card) :
    ∃ U W, Wide U W ∧ ∃ g h, Predicts G U W g h := by
  obtain ⟨U, hu, hc, he⟩ := thin_rows (g := f) hs hn fun a ha => (mem_filter.mp ha).2
  let W := (U ∪ U.image f.symm ∪ D)ᶜ
  have hw (b : V) (hb : b ∈ W) : b ∉ U ∧ f b ∉ U ∧ b ∉ D := by
    simp only [W, mem_compl, mem_union, not_or] at hb
    exact ⟨hb.1.1, fun h => hb.1.2 (mem_image.mpr ⟨f b, h, f.symm_apply_apply b⟩), hb.2⟩
  refine ⟨U, W, ⟨disjoint_left.mpr fun b hb hh => (hw b hh).1 hb, by omega, ?_⟩,
    f, f, he, fun b hb => (hw b hb).2.1, ?_⟩
  · have := card_union_le U (U.image f.symm)
    have := card_union_le (U ∪ U.image f.symm) D
    have : (U.image f.symm).card ≤ U.card := card_image_le
    unfold W
    rw [card_compl]
    omega
  · have hzero : faults G U W f f = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨ht, hne⟩ := mem_filter.mp ht
      obtain ⟨ha, hb⟩ := mem_product.mp ht
      exact hne (hf t.1 (mem_filter.mp (hu ha)).1 t.2 (mem_compl.mpr (hw _ hb).2.2))
    simp [hzero]

private def Copies (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∃ b, b ≠ a ∧ ∃ D : Finset V, D.card ≤ 2 ∧
    ∀ z ∉ S, z ∉ D → (G.Adj a z ↔ G.Adj b z)

private theorem add_motion (hc : Copies G S) {D : Finset V} (hd : D.card ≤ 2)
    {f : Equiv.Perm V} (hf : Agree G (G.comap f) Dᶜ) :
    Copies G (S ∪ Marker.moved Dᶜ f) := by
  intro a ha
  rcases mem_union.mp ha with h | h
  · obtain ⟨b, hb, E, he, heq⟩ := hc a h
    exact ⟨b, hb, E, he, fun z hz => heq z fun hh => hz (mem_union_left _ hh)⟩
  · obtain ⟨ha, hm⟩ := mem_filter.mp h
    refine ⟨f a, hm, D, hd, fun z hz hzd => ?_⟩
    have hz' : f z = z := by
      by_contra hn
      exact hz (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hzd, hn⟩))
    have hh : G.Adj a z ↔ G.Adj (f a) (f z) := hf a ha z (mem_compl.mpr hzd)
    rwa [hz'] at hh

private theorem small_motions (hn : 64 ≤ Fintype.card V) (hc : Copies G S)
    (hs : Fintype.card V ≤ 8 * S.card) (hs' : 4 * S.card ≤ Fintype.card V) :
    ∃ U W, Wide U W ∧ ∃ g h, Predicts G U W g h := by
  have hex (a : V) : ∃ b, ∃ D : Finset V, D.card ≤ 2 ∧
      (a ∈ S → b ≠ a ∧ ∀ z ∉ S, z ∉ D → (G.Adj a z ↔ G.Adj b z)) := by
    by_cases ha : a ∈ S
    · obtain ⟨b, hb, D, hd, he⟩ := hc a ha
      exact ⟨b, D, hd, fun _ => ⟨hb, he⟩⟩
    · exact ⟨a, ∅, by simp, fun hh => (ha hh).elim⟩
  choose g D hd he using hex
  obtain ⟨U, hu, hc, hg⟩ := thin_rows (g := g) hs hn fun a ha => (he a ha).1
  refine ⟨U, Sᶜ, ⟨disjoint_left.mpr fun _ h h' => mem_compl.mp h' (hu h),
    by omega, by rw [card_compl]; omega⟩, g, id, hg,
    fun b hb hh => mem_compl.mp hb (hu hh), ?_⟩
  let R (a : V) := (D a).image (Prod.mk a)
  have hsub : faults G U Sᶜ g id ⊆ univ.biUnion R := by
    intro t ht
    obtain ⟨ht, hne⟩ := mem_filter.mp ht
    obtain ⟨ha, hb⟩ := mem_product.mp ht
    have hm : t.2 ∈ D t.1 := by
      by_contra hm
      exact hne ((he _ (hu ha)).2 _ (mem_compl.mp hb) hm)
    exact mem_biUnion.mpr ⟨t.1, mem_univ _, mem_image.mpr ⟨t.2, hm, rfl⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ a, (R a).card := card_biUnion_le
    _ ≤ ∑ _a : V, 2 := sum_le_sum fun a _ => card_image_le.trans (hd a)
    _ = _ := by simp [Nat.mul_comm]

/-- Every failure of vertex reconstruction predicts a rectangle covering
at least n²/128 unordered pairs, with at most 2n errors. -/
theorem prediction_of_not_reconstructible (hn : 64 ≤ Fintype.card V)
    (h : ¬Reconstructible G) :
    ∃ U W, Wide U W ∧ ∃ g h, Predicts G U W g h := by
  let T := (univ : Finset V).powerset.filter fun S =>
    4 * S.card ≤ Fintype.card V ∧ Copies G S
  have ht : T.Nonempty := ⟨∅, by simp [T, Copies]⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image T card ht
  obtain ⟨hs, hc⟩ := (mem_filter.mp hS).2
  by_cases hh : Fintype.card V ≤ 8 * S.card
  · exact small_motions hn hc hh hs
  have hb : (S.card < (mobile G).card) := by
    have h' := mt (reconstructible_of_few_mobile (G := G)) h
    omega
  obtain ⟨a, ha, has⟩ := exists_mem_notMem_of_card_lt_card hb
  obtain ⟨D, hd, had, f, haf, hf⟩ := (mem_filter.mp ha).2
  by_cases hl : Fintype.card V ≤ 8 * (Marker.moved Dᶜ f).card
  · exact large_motion hn hd hf hl
  have hi : S ∪ Marker.moved Dᶜ f ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_, add_motion hc hd hf⟩
    have := card_union_le S (Marker.moved Dᶜ f)
    omega
  have hsub : S ⊂ S ∪ Marker.moved Dᶜ f := by
    refine ⟨subset_union_left, fun hr => has (hr (mem_union_right _ ?_))⟩
    exact mem_filter.mpr ⟨mem_compl.mpr had, haf⟩
  exact (not_lt_of_ge (hmax _ hi) (card_lt_card hsub)).elim

end TruthMines.Results.GraphReconstruction
