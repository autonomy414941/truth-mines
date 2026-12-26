module

public import TruthMines.Results.PartialCubeGap.Assembly

/-!
# Shattering in the assembly

A shattered set spanning two blocks cannot use two sites in either
block. The two opposite singleton patterns, each together with a positive
site in another block, would have to lie on the same chain. Nor can
three blocks occur. With the last two sites positive the first block
must be finished, so the first label is fixed.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap.Plan

open Finset

variable {P I : Type} [Fintype I] [DecidableEq I] {L : Plan P I}
  {s : Finset (I × Bit)} {i j : I}

private theorem one_block (h : L.graph.Shatters s) (i : I) : (part s i).card ≤ 3 := by
  have hh : seed.Shatters (part s i) := by
    intro t ht
    have sub : t.map (atLine i) ⊆ s := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      exact mem_part.mp (ht hx)
    obtain ⟨u,hu,he⟩ := h sub
    refine ⟨_,projected hu i,?_⟩
    rw [← part_line t i, ← he]
    ext x
    simp
  exact hh.card_le_vcDim.trans_eq rank_seed

private theorem omit_site (h : L.graph.Shatters s) {x : Bit} (hx : (i,x) ∈ s) :
    ∃ t ∈ L.graph, x ∉ part t i ∧ ∀ z ∈ s, z ≠ (i,x) → z ∈ t := by
  obtain ⟨t,ht,he⟩ := h (erase_subset (i,x) s)
  refine ⟨t, ht, fun ha => notMem_erase (i,x) s
    (he ▸ mem_inter.mpr ⟨hx,mem_part.mp ha⟩), fun z hz hn => ?_⟩
  have hm : z ∈ s.erase (i,x) := mem_erase.mpr ⟨hn,hz⟩
  rw [← he] at hm
  exact (mem_inter.mp hm).2

private theorem single_site (h : L.graph.Shatters s) {x y z : Bit}
    (hx : (i,x) ∈ s) (hy : (i,y) ∈ s) (hz : (j,z) ∈ s) (hne : j ≠ i) : x = y := by
  by_contra hn
  obtain ⟨u,hu,hux,h₁⟩ := omit_site h hx
  obtain ⟨v,hv,hvy,h₂⟩ := omit_site h hy
  have huy : y ∈ part u i := mem_part.mpr (h₁ _ hy (by simp [Ne.symm hn]))
  have hvx : x ∈ part v i := mem_part.mpr (h₂ _ hx (by simp [hn]))
  have uj : (part u j).Nonempty := ⟨z,mem_part.mpr (h₁ _ hz (by simp [hne]))⟩
  have vj : (part v j).Nonempty := ⟨z,mem_part.mpr (h₂ _ hz (by simp [hne]))⟩
  obtain ⟨p,hp⟩ := two_blocks hu uj ⟨y,huy⟩ hne
  obtain ⟨q,hq⟩ := two_blocks hv vj ⟨x,hvx⟩ hne
  obtain rfl := hp.same hq uj vj ⟨y,huy⟩ ⟨x,hvx⟩ hne
  rcases (L.chain p i).total _ (hp.path i) _ (hq.path i) with ha | ha
  · exact hvy (ha huy)
  exact hux (ha hvx)

omit [Fintype I] in
private theorem active (hi : i ∈ s.image Prod.fst) : (part s i).Nonempty := by
  obtain ⟨⟨j,x⟩,hx,rfl⟩ := mem_image.mp hi
  exact ⟨x,mem_part.mpr hx⟩

private theorem forbidden (h : L.graph.Shatters s) {k : I}
    (hi : i ∈ s.image Prod.fst) (hj : j ∈ s.image Prod.fst) (hk : k ∈ s.image Prod.fst)
    (hij : order i < order j) (hjk : order j < order k) : False := by
  obtain ⟨x,hx⟩ := active hi
  obtain ⟨y,hy⟩ := active hj
  obtain ⟨z,hz⟩ := active hk
  obtain ⟨t,ht,hn,hs⟩ := omit_site h (mem_part.mp hx)
  obtain ⟨u,hu,hsub⟩ := h.exists_superset
  have tj : (part t j).Nonempty := ⟨y,mem_part.mpr (hs _ (mem_part.mp hy)
    (fun e => hij.ne (congrArg order (Prod.mk.inj e).1.symm)))⟩
  have tk : (part t k).Nonempty := ⟨z,mem_part.mpr (hs _ (mem_part.mp hz)
    (fun e => (hij.trans hjk).ne (congrArg order (Prod.mk.inj e).1.symm)))⟩
  have uj : (part u j).Nonempty := ⟨y,part_subset hsub _ hy⟩
  have uk : (part u k).Nonempty := ⟨z,part_subset hsub _ hz⟩
  have hne : j ≠ k := fun he => hjk.ne (congrArg order he)
  obtain ⟨p,hp⟩ := two_blocks ht tj tk hne
  obtain ⟨q,hq⟩ := two_blocks hu uj uk hne
  obtain rfl := hp.same hq tj uj tk uk hne
  rw [hp.early _ _ _ hij hjk tj tk] at hn
  exact hn (hq.bound _ (part_subset hsub _ hx))

private theorem few_blocks (h : L.graph.Shatters s) : (s.image Prod.fst).card ≤ 2 := by
  by_contra! hmany
  let t := s.image Prod.fst
  change 2 < t.card at hmany
  obtain ⟨i,hi,least⟩ := t.exists_min_image order (card_pos.mp (by omega))
  have he := card_erase_add_one hi
  obtain ⟨j,hj,k,hk,hne⟩ := one_lt_card.mp (show 1 < (t.erase i).card by omega)
  have before (u) (hu : u ∈ t.erase i) : order i < order u := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hu
    exact (least u hm).lt_of_ne fun e => hn ((Fintype.equivFin I).injective e.symm)
  rcases lt_or_gt_of_ne (show order j ≠ order k from
    fun e => hne ((Fintype.equivFin I).injective e)) with ht | ht
  · exact forbidden h hi (mem_erase.mp hj).2 (mem_erase.mp hk).2 (before _ hj) ht
  exact forbidden h hi (mem_erase.mp hk).2 (mem_erase.mp hj).2 (before _ hk) ht

theorem graph_vc (L : Plan P I) : L.graph.vcDim ≤ 3 := by
  apply Finset.sup_le
  intro s hs
  have h := mem_shatterer.mp hs
  by_cases hm : 1 < (s.image Prod.fst).card
  · have inj : Set.InjOn Prod.fst (s : Set (I × Bit)) := by
      rintro ⟨i,x⟩ hx ⟨j,y⟩ hy (e : i = j)
      subst j
      obtain ⟨k,hk,hki⟩ := exists_mem_ne hm i
      obtain ⟨z,hz⟩ := active hk
      rw [single_site h hx hy (mem_part.mp hz) hki]
    rw [← card_image_iff.mpr inj]
    exact (few_blocks h).trans (by decide)
  rcases s.eq_empty_or_nonempty with h0 | ⟨⟨i,x⟩,hx⟩
  · simp [h0]
  have he : s = (part s i).map (atLine i) := by
    apply on_one
    intro j hne
    by_contra hn
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hn
    exact hne (card_le_one_iff.mp (Nat.le_of_not_gt hm)
      (mem_image_of_mem Prod.fst (mem_part.mp hy)) (mem_image_of_mem Prod.fst hx))
  exact (congrArg card he).le.trans ((card_map _).le.trans (one_block h i))

end TruthMines.Results.PartialCubeGap.Plan
