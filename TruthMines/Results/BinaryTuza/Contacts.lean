module

public import TruthMines.Results.BinaryTuza.Reserves

/-!
# Contacts with singles

A triangle with an unused element and no compulsory spine meets a single.
Its other two elements must both be in the enlarged regions. Such triangles
are the only possible obstructions to the linear cut.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset Geometry Piece

variable {α : Type} [DecidableEq α] {n : ℕ} {M : Geometry n α} {F : Family α}
  {B : Book α} {r d s t : Finset α} {x y z : α}

/-- Two triangles with exactly one index in common form a book. -/
lemma Fits.attach (hs : M.Line s) (ht : M.Line t) (hx : x ∈ s) (hy : x ∈ t)
    (hu : ∀ i ∈ s, i ∈ t → i = x) : Fits M cutScore (s ∪ t) 7 := by
  let B : Book α := ⟨x, s.erase x, t.erase x⟩
  have hb : B.Valid M := by
    refine ⟨hs.pair hx, ht.pair hy, disjoint_left.mpr ?_⟩
    intro i hi hj
    exact (mem_erase.mp hi).1 (hu i (mem_erase.mp hi).2 (mem_erase.mp hj).2)
  refine (Fits.one (g := book B) cutScore hb).mono ?_ le_rfl
  intro i hi
  change i ∈ B.support at hi
  simp only [B, Book.support, Book.spokes, mem_insert, mem_union, mem_erase] at hi ⊢
  rcases hi with rfl | ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl hx
  · exact Or.inl h
  · exact Or.inr h

lemma Region.sub (h : Region M B r d) : B.support ⊆ r := by
  cases h with
  | plain => exact Subset.rfl
  | extended _ _ => exact subset_insert ..

lemma Region.due_sub (h : Region M B r d) : d ⊆ r := by
  cases h with
  | plain => exact singleton_subset_iff.mpr B.mem_base
  | extended _ _ => exact empty_subset _

private lemma Region.avoid_base (h : Region M B r d) (hb : B.Valid M)
    (he : B.base ∉ d) (ht : M.Triple B.base y z) :
    ∃ t, M.Line t ∧ t ⊆ r ∧ B.base ∉ t ∧ y ∉ t := by
  cases h with
  | plain => exact (he (mem_singleton_self _)).elim
  | extended w hw =>
    obtain ⟨C, hc, hbase, hs⟩ := hb.rotate hw
    have ne : y ≠ C.base := by
      rw [hbase]
      rintro rfl
      exact hb.missing hw _ ht
    obtain ⟨t, hlt, hsub, hy⟩ := hc.avoid ne
    rw [Book.support, hbase, hs] at hsub
    have hn : B.base ∉ insert w B.spokes := by
      simp [hb.base_notMem, show B.base ≠ w from fun e => hw.1 (congrArg _ e.symm)]
    exact ⟨t, hlt, hsub.trans (insert_subset_insert _ B.spokes_sub), fun h => hn (hsub h), hy⟩

lemma Region.avoid_pair (h : Region M B r d) (hb : B.Valid M)
    (hx : x ∉ d) (hy : y ∉ d) (ht : M.Triple x y z)
    (hn : ¬(x ∈ B.spokes ∧ y ∈ B.spokes)) :
    ∃ t, M.Line t ∧ t ⊆ r ∧ x ∉ t ∧ y ∉ t := by
  by_cases ex : x = B.base
  · subst x
    exact h.avoid_base hb hx ht
  by_cases ey : y = B.base
  · subst y
    obtain ⟨t, hl, hs, ha, hb⟩ := h.avoid_base hb hy ht.swap
    exact ⟨t, hl, hs, hb, ha⟩
  by_cases ha : x ∈ B.spokes
  · obtain ⟨t, hl, hs, hx'⟩ := hb.avoid ex
    exact ⟨_, hl, hs.trans h.sub, hx', fun hy' => hn ⟨ha, (mem_insert.mp (hs hy')).resolve_left ey⟩⟩
  · obtain ⟨t, hl, hs, hy'⟩ := hb.avoid ey
    exact ⟨_, hl, hs.trans h.sub, fun hx' => ha ((mem_insert.mp (hs hx')).resolve_left ex), hy'⟩

namespace Layout

variable (L : Layout M F)

lemma due_sub {g : Piece α} (hg : g ∈ F) : L.due g ⊆ L.region g := by
  cases g with
  | single s => rw [(L.single_eq _ hg).2]; exact empty_subset _
  | book b => exact (L.book_eq b hg).due_sub

lemma single_unpaid (hs : single s ∈ F) (hx : x ∈ s) : x ∉ L.fixed := by
  intro he
  obtain ⟨g, hg, h⟩ := mem_biUnion.mp he
  have heq : g = single s := L.sep.elim hg hs fun hd =>
    disjoint_left.mp hd (L.due_sub hg h) (L.sub hs hx)
  subst g
  rw [(L.single_eq _ hs).2] at h
  exact notMem_empty _ h

lemma meets_single (hF : Optimal M cutScore F) (ht : M.Triple x y z)
    (hz : z ∉ L.used) (hx : x ∉ L.fixed) (hy : y ∉ L.fixed) :
    ∃ s, single s ∈ F ∧ (x ∈ s ∨ y ∈ s) := by
  by_contra hn
  have hb : 5 ≤ (∑ g ∈ (∅ : Family α), cutScore g) + 2 * ({x, y} : Finset α).card := by
    refine hF.charge (empty_subset _) (Fits.line cutScore ht.line) L.sep ?_
    intro g hg _
    have hz' : z ∉ L.region g := fun h => hz (L.mem_used hg h)
    by_cases hd : Disjoint (L.region g) {x, y, z}
    · exact Or.inl (((Fits.one _ (hF.valid _ hg)).mono (L.sub hg) le_rfl).sdiff hd)
    obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp hd
    have hei : i = x ∨ i = y := by
      simp only [mem_insert, mem_singleton] at hi'
      exact hi'.imp_right fun h => h.resolve_right fun he => hz' (he ▸ hi)
    refine Or.inr ⟨⟨i, mem_inter.mpr ⟨hi, by simpa using hei⟩⟩, ?_⟩
    cases g with
    | single s =>
      rw [(L.single_eq _ hg).1] at hi
      exact (hn ⟨s, hg, hei.imp (fun e : i = x => e ▸ hi) (fun e : i = y => e ▸ hi)⟩).elim
    | book B =>
      have hB : B.Valid M := hF.valid _ hg
      have hs : ¬(x ∈ B.spokes ∧ y ∈ B.spokes) := by
        rintro ⟨hxs, hys⟩
        rcases hB.complete hxs hys ht with he | hc
        · exact no_spare_pivot hF hg (fun h => hz (L.occupied_sub h)) he
        · exact hz (L.full _ hg z hc)
      obtain ⟨t, hl, hsub, hxt, hyt⟩ := (L.book_eq _ hg).avoid_pair hB
        (fun h => hx (L.mem_fixed hg h)) (fun h => hy (L.mem_fixed hg h)) ht hs
      refine (Fits.line cutScore hl).mono (fun j hj => mem_sdiff.mpr ⟨hsub hj, ?_⟩) le_rfl
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact hxt hj
      · exact hyt hj
      · exact hz' (hsub hj)
  rw [sum_empty] at hb
  have := card_le_two (a := x) (b := y)
  omega

lemma no_two_loose (hF : Optimal M cutScore F) (ht : M.Triple x y z)
    (hx : x ∉ L.fixed) (hy : y ∉ L.used) (hz : z ∉ L.used) : False := by
  have hy' : y ∉ L.fixed := by
    intro he
    obtain ⟨g, hg, h⟩ := mem_biUnion.mp he
    exact hy (L.mem_used hg (L.due_sub hg h))
  obtain ⟨s, hs, h⟩ := L.meets_single hF ht hz hx hy'
  have hxs := h.resolve_right fun h => hy (L.mem_single hs h)
  have hl : M.Line s := hF.valid _ hs
  have ha : Fits M cutScore (s ∪ {x, y, z}) 7 := by
    refine Fits.attach hl ht.line hxs (mem_insert_self ..) ?_
    intro i hi hi'
    simp only [mem_insert, mem_singleton] at hi'
    exact hi'.resolve_right fun h => h.elim
      (fun he => hy (he ▸ L.mem_single hs hi)) (fun he => hz (he ▸ L.mem_single hs hi))
  have he : 7 ≤ ({single s} : Family α).sum cutScore := by
    refine hF.exchange (singleton_subset_iff.mpr hs) ha fun g hg hn => ?_
    have hd : Disjoint s g.support := hF.sep hs hg (by rintro rfl; exact hn (mem_singleton_self _))
    have hsub : g.support ⊆ L.used := fun _ h => L.mem_used hg (L.sub hg h)
    exact disjoint_union_left.mpr ⟨hd, by
      simp [disjoint_insert_left, disjoint_left.mp hd hxs,
        show y ∉ g.support from fun h => hy (hsub h), show z ∉ g.support from fun h => hz (hsub h)]⟩
  simp [cutScore] at he

end Layout
end TruthMines.Results.BinaryTuza
