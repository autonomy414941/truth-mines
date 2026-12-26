module

public import TruthMines.Results.PartialCubeGap.Assembly

/-!
# Shortest paths in the assembly

Within one point, use the last block of disagreement. Across different
points, reserve the only possibly common block. Remove sites from the
last occupied block other than the reserved one. When only the reserved
block remains, its local graph supplies the path.
-/

@[expose] public section

namespace TruthMines.Results.PartialCubeGap.Plan

open Finset

variable {P I : Type} [Fintype I] [DecidableEq I] {L : Plan P I}
    {s t : Finset (I × Bit)} {p : P} {i : I}

private theorem Along.trim (h : L.Along p s)
    (last : ∀ j k, order i < order j → order j < order k →
      (part s j).Nonempty → (part s k).Nonempty → False)
    {x : Bit} (hc : (part s i).erase x ∈ (L.chain p i).rows) :
    s.erase (i,x) ∈ L.graph := by
  apply Along.mem (p := p)
  constructor
  · intro j
    by_cases e : j = i
    · rwa [e, part_erase]
    rw [part_erase_of_ne _ e]
    exact h.path j
  intro u j k hu hj h₁ h₂
  have ha := h₁.mono (part_subset (erase_subset _ _) _)
  have hb := h₂.mono (part_subset (erase_subset _ _) _)
  have ne : u ≠ i := fun e => last j k (e ▸ hu) hj ha hb
  rw [part_erase_of_ne _ ne]
  exact h.early u j k hu hj ha hb

private theorem from_larger (hs : L.Along p s) (ht : L.Along p t)
    (hne : ¬part s i ⊆ part t i)
    (agree : ∀ j, order i < order j → part s j = part t j) : Move L.graph s t := by
  obtain ⟨x,hx,hn,hc⟩ := (L.chain p i).reduce (hs.path i) (ht.path i) hne
  refine .inl ⟨(i,x), mem_part.mp hx, fun h => hn (mem_part.mpr h), hs.trim ?_ hc⟩
  intro j k hij hjk hj hk
  rw [agree _ hij] at hj
  rw [agree _ (hij.trans hjk)] at hk
  apply hne
  rw [ht.early i j k hij hjk hj hk]
  exact hs.bound i

private theorem within (hs : L.Along p s) (ht : L.Along p t) (hn : s ≠ t) :
    Move L.graph s t ∨ Move L.graph t s := by
  classical
  have hex : ∃ i, part s i ≠ part t i := by
    by_contra! h
    exact hn (part_ext h)
  obtain ⟨j,hj⟩ := hex
  obtain ⟨i,hi,hm⟩ := (univ.filter fun k => part s k ≠ part t k).exists_max_image order
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have he (k) (hk : order i < order k) : part s k = part t k := by
    by_contra h
    exact hk.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  by_cases h : part s i ⊆ part t i
  · exact .inr (from_larger ht hs (fun h' => (mem_filter.mp hi).2
      (Subset.antisymm h h')) (fun k hk => (he k hk).symm))
  exact .inl (from_larger hs ht h he)

private theorem local_move (L : Plan P I) (i : I) (x y : Finset Bit)
    (h : Move seed x y) :
    Move L.graph (x.map (atLine i)) (y.map (atLine i)) := by
  rcases h with ⟨j,hj,hn,hu⟩ | ⟨j,hj,hn,hu⟩
  · exact .inl ⟨atLine i j, (mem_map' _).mpr hj, fun he => hn ((mem_map' _).mp he),
      by rw [← map_erase]; exact L.local_mem i hu⟩
  exact .inr ⟨atLine i j, (mem_map' _).mpr hj, fun he => hn ((mem_map' _).mp he),
    by rw [← map_insert]; exact L.local_mem i hu⟩

private theorem outside (hs : s ∈ L.graph)
    (sep : ∀ j, j ≠ i → (part s j).Nonempty → part t j = ∅)
    (occ : ∃ j, j ≠ i ∧ (part s j).Nonempty) : Move L.graph s t := by
  classical
  obtain ⟨u,hu,ho⟩ := occ
  obtain ⟨v,hv,hm⟩ := (univ.filter fun k => k ≠ i ∧ (part s k).Nonempty).exists_max_image
    order ⟨u,mem_filter.mpr ⟨mem_univ _,hu,ho⟩⟩
  obtain ⟨hvi, hvs⟩ := (mem_filter.mp hv).2
  have hn := sep v hvi hvs
  rcases mem_graph.mp hs with ⟨j,x,hx,rfl⟩ | ⟨p,hp⟩
  · obtain rfl : v = j := by_contra fun h => hvs.ne_empty (part_line_of_ne x h)
    rw [part_line] at hvs
    obtain ⟨b,hb,_,hdel⟩ := (steps_seed _ hx _ empty_seed hvs.ne_empty).resolve_right (by simp)
    refine .inl ⟨atLine v b, (mem_map' _).mpr hb, ?_, ?_⟩
    · exact fun h => notMem_empty b (hn ▸ (mem_part.mpr h))
    rw [← map_erase]
    exact L.local_mem _ hdel
  obtain ⟨b,hb,hdel⟩ := (L.chain p v).down _ (hp.path v) hvs.ne_empty
  refine .inl ⟨(v,b), mem_part.mp hb, fun h => notMem_empty b (hn ▸ (mem_part.mpr h)),
    hp.trim ?_ hdel⟩
  intro j k hvj hjk hj hk
  have eq (z) (hz : order v < order z) (hz' : (part s z).Nonempty) : z = i := by
    by_contra h
    exact hz.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,h,hz'⟩))
  exact hjk.ne (congrArg order ((eq _ hvj hj).trans (eq _ (hvj.trans hjk) hk).symm))

private theorem separated (hs : s ∈ L.graph) (ht : t ∈ L.graph) (hne : s ≠ t)
    (i : I) (hi : ∀ j, j ≠ i → ¬((part s j).Nonempty ∧ (part t j).Nonempty)) :
    Move L.graph s t ∨ Move L.graph t s := by
  by_cases h : ∃ j, j ≠ i ∧ (part s j).Nonempty
  · exact .inl (outside hs (fun j hj ho => by_contra fun he =>
      hi j hj ⟨ho,nonempty_iff_ne_empty.mpr he⟩) h)
  by_cases g : ∃ j, j ≠ i ∧ (part t j).Nonempty
  · exact .inr (outside ht (fun j hj ho => by_contra fun he =>
      hi j hj ⟨nonempty_iff_ne_empty.mpr he,ho⟩) g)
  have es := on_one (s := s) (i := i) fun j hj => by_contra fun he =>
    h ⟨j,hj,nonempty_iff_ne_empty.mpr he⟩
  have et := on_one (s := t) (i := i) fun j hj => by_contra fun he =>
    g ⟨j,hj,nonempty_iff_ne_empty.mpr he⟩
  have neq : part s i ≠ part t i := fun e => hne (es.trans
    ((congrArg (map (atLine i)) e).trans et.symm))
  have hm := local_move L i _ _ (steps_seed _ (projected hs i) _ (projected ht i) neq)
  exact .inl (by rwa [← es, ← et] at hm)

theorem graph_steps [Nonempty I] (L : Plan P I) : Steps L.graph := by
  apply steps_of_either
  intro s hs t ht hn
  by_cases h : ∃ i, (part s i).Nonempty ∧ (part t i).Nonempty
  · obtain ⟨i,hi,hi'⟩ := h
    by_cases h : ∃ j, j ≠ i ∧ (part s j).Nonempty ∧ (part t j).Nonempty
    · obtain ⟨j,hne,hj,hj'⟩ := h
      obtain ⟨p,hp⟩ := two_blocks hs hj hi hne
      obtain ⟨q,hq⟩ := two_blocks ht hj' hi' hne
      obtain rfl := hp.same hq hj hj' hi hi' hne
      exact within hp hq hn
    exact separated hs ht hn i fun j hj hg => h ⟨j,hj,hg⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  exact separated hs ht hn i fun j _ hg => h ⟨j,hg⟩

end TruthMines.Results.PartialCubeGap.Plan
