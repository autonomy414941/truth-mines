module

public import TruthMines.ShortLinkReconstruction.CanonicalCorners
public import TruthMines.ShortLinkReconstruction.MarkedCarrierOne

/-!
# Productive transitions of all unrecovered short edges
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

/-- The canonical corner embedding into global target labels. -/
noncomputable def cornerEmbedding {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) : ↑t.val ↪ V :=
  (canonicalCorner g t).toEmbedding.trans (Function.Embedding.subtype _)

/-- Image of a local face using the canonical corner embedding. -/
noncomputable def localImage {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (e : Finset U) : Finset V :=
  (Finset.univ.filter fun a : ↑t.val => a.val ∈ e).map (cornerEmbedding g t)

theorem mem_localImage {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (e : Finset U) (v : V) :
    v ∈ localImage g t e ↔ ∃ a : ↑t.val, a.val ∈ e ∧ (canonicalCorner g t a).val = v := by
  simp only [localImage, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem localImage_card {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) {e : Finset U}
    (he : e ⊆ t.val) : (localImage g t e).card = e.card := by
  let F := Finset.univ.filter fun a : ↑t.val => a.val ∈ e
  have hm : F.map (Function.Embedding.subtype fun a => a ∈ t.val) = e := by
    ext a
    constructor
    · rintro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp hb).2
    · intro ha
      exact Finset.mem_map.mpr ⟨⟨a, he ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  calc
    _ = F.card := Finset.card_map _
    _ = _ := by simpa only [Finset.card_map] using congrArg Finset.card hm

theorem localImage_inter {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (e f : Finset U) :
    localImage g t (e ∩ f) = localImage g t e ∩ localImage g t f := by
  unfold localImage
  rw [finset_map_inter_relabel]
  congr 1
  ext a
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The restriction of the corner embedding to a ridge maps to the marked
ridge, regardless of whether the two facets agree on each individual corner. -/
theorem localImage_ridge {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) {t u : ↑S.facets}
    (h : (facetGraph S.facets).Adj t u) :
    localImage g t (t.val ∩ u.val) = (g t).val ∩ (g u).val := by
  obtain ⟨a, ha⟩ := facet_ridge_omitted_corner S h
  have hTgt := canonical_corner_ridge g h a ha
  ext z
  rw [mem_localImage, ha, hTgt]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hne : c ≠ a := fun e => (Finset.mem_erase.mp hc).1 (congrArg Subtype.val e)
    exact Finset.mem_erase.mpr ⟨fun e => hne ((canonicalCorner g t).injective (Subtype.ext e)),
      (canonicalCorner g t c).property⟩
  · intro hz
    obtain ⟨hne, hzt⟩ := Finset.mem_erase.mp hz
    obtain ⟨c, hc⟩ := (canonicalCorner g t).surjective ⟨z, hzt⟩
    have hval : (canonicalCorner g t c).val = z := congrArg Subtype.val hc
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, c.property⟩, hval⟩
    intro he
    have eq : c = a := Subtype.ext he
    exact hne (hval.symm.trans (congrArg (fun q => (canonicalCorner g t q).val) eq))

/-- The source edge in the middle tetrahedron is the intersection of its
two incident ridges. The corresponding target pair is their marked
intersection. -/
theorem localImage_of_star_neighbours {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U) (he : e.card = 2)
    {t u w : ↑S.facets} (hu : (facetGraph S.facets).Adj t u) (hw : (facetGraph S.facets).Adj t w)
    (huw : u ≠ w) (heT : e ⊆ t.val) (heU : e ⊆ u.val) (heW : e ⊆ w.val) :
    localImage g t e = ((g t).val ∩ (g u).val) ∩ ((g t).val ∩ (g w).val) := by
  let r := t.val ∩ u.val
  let s := t.val ∩ w.val
  have hr : r.card = 3 := hu.2
  have hs : s.card = 3 := hw.2
  have hne : r ≠ s := fun h => huw (ridge_neighbour_inj S t u w hu hw h)
  have hb : (r ∩ s).card ≤ 2 := by
    by_contra! h
    have eq : r ∩ s = r := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hr]; omega)
    have sub : r ⊆ s := by rw [← eq]; exact Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le sub (by rw [hr, hs]))
  have hE : e = r ∩ s := Finset.eq_of_subset_of_card_le
    (Finset.subset_inter (Finset.subset_inter heT heU) (Finset.subset_inter heT heW))
    (by rw [he]; exact hb)
  rw [hE, localImage_inter]
  change localImage g t (t.val ∩ u.val) ∩ localImage g t (t.val ∩ w.val) = _
  rw [localImage_ridge g hu, localImage_ridge g hw]

theorem edgeCarrier_subset_localImage [Fintype V] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U) (he : e.card = 2)
    (t : ↑S.facets) (ht : e ⊆ t.val) : edgeCarrier g e ⊆ localImage g t e := by
  obtain ⟨u, hU, w, hW, hne, hu, hw⟩ := edge_star_two S e he t ht
  rw [localImage_of_star_neighbours g e he hu hw hne ht hU hW]
  intro z hz
  have h := (mem_edgeCarrier g e z).mp hz
  exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h t ht, h u hU⟩,
    Finset.mem_inter.mpr ⟨h t ht, h w hW⟩⟩

theorem localImage_eq_pair {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (a b : ↑t.val) :
    localImage g t {a.val, b.val} = {(canonicalCorner g t a).val, (canonicalCorner g t b).val} := by
  ext z
  rw [mem_localImage]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨c, h | h, rfl⟩
    · exact Or.inl (congrArg (fun q => (canonicalCorner g t q).val) (Subtype.ext h))
    · exact Or.inr (congrArg (fun q => (canonicalCorner g t q).val) (Subtype.ext h))
  · intro h
    rcases h with h | h
    · exact ⟨a, Or.inl rfl, h.symm⟩
    · exact ⟨b, Or.inr rfl, h.symm⟩

theorem localImage_of_recovered [Fintype V] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) {e : Finset U}
    (he : e.card = 2) (ht : e ⊆ t.val) (hC : (edgeCarrier g e).card = 2) :
    localImage g t e = edgeCarrier g e := by
  obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp he
  let a' : ↑t.val := ⟨a, ht (by simp [h])⟩
  let b' : ↑t.val := ⟨b, ht (by simp [h])⟩
  rw [h]
  change localImage g t {a'.val, b'.val} = edgeCarrier g {a'.val, b'.val}
  exact (localImage_eq_pair g t a' b').trans
    (edgeCarrier_eq_canonical_pair g t a' b' (fun e => hab (congrArg Subtype.val e)) (h ▸ hC)).symm

/-- The pair occurring between the two cycle neighbours of a facet. -/
def markedMiddle {K : ClosedTriangulation V} (T : Fin 6 → ↑K.facets) (i : Fin 6) : Finset V :=
  ((T (i - 1)).val ∩ (T i).val) ∩ ((T i).val ∩ (T (i + 1)).val)

theorem marked_middle_is_local_edge {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U) (he : e.card = 2)
    (T : Fin 6 ↪ ↑K.facets)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    (hScope : ∀ t : ↑K.facets, t ∈ Set.range T ↔ e ⊆ (g.symm t).val)
    (i : Fin 6) : localImage g (g.symm (T i)) e = markedMiddle T i := by
  have heT (j : Fin 6) : e ⊆ (g.symm (T j)).val := (hScope (T j)).mp ⟨j, rfl⟩
  have hu := g.symm.map_rel_iff.mpr ((hT i (i - 1)).mpr (Or.inl rfl))
  have hw := g.symm.map_rel_iff.mpr ((hT i (i + 1)).mpr (Or.inr rfl))
  have hne : g.symm (T (i - 1)) ≠ g.symm (T (i + 1)) := fun h =>
    (hex_pred_succ_nonadj i).1 (T.injective (g.symm.injective h))
  have h := localImage_of_star_neighbours g e he hu hw hne (heT i) (heT (i - 1)) (heT (i + 1))
  rw [g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply] at h
  simpa only [markedMiddle, Finset.inter_comm (T (i - 1)).val (T i).val] using h

theorem rolling_middle_changes {K : ClosedTriangulation V} (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L) (i : Fin 6) :
    markedMiddle T i ≠ markedMiddle T (i + 1) := by
  have h : ∀ j : Fin 6,
      (rollingFacet (j - 1) ∩ rollingFacet j) ∩ (rollingFacet j ∩ rollingFacet (j + 1)) ≠
      (rollingFacet ((j + 1) - 1) ∩ rollingFacet (j + 1)) ∩
        (rollingFacet (j + 1) ∩ rollingFacet ((j + 1) + 1)) := by decide
  intro he
  simp only [markedMiddle, hM, finset_map_inter_relabel, Finset.map_inj] at he
  exact h i he

private theorem local_transition_from_middle {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U) (he : e.card = 2)
    (T : Fin 6 ↪ ↑K.facets)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    (hScope : ∀ t : ↑K.facets, t ∈ Set.range T ↔ e ⊆ (g.symm t).val)
    (hMove : ∀ i, markedMiddle T i ≠ markedMiddle T (i + 1))
    {t s : ↑S.facets} (hab : (facetGraph S.facets).Adj t s) (ht : e ⊆ t.val) (hs : e ⊆ s.val) :
    localImage g t e ≠ localImage g s e := by
  obtain ⟨i, hi⟩ := (hScope (g t)).mpr (by simpa only [g.symm_apply_apply] using ht)
  obtain ⟨j, hj⟩ := (hScope (g s)).mpr (by simpa only [g.symm_apply_apply] using hs)
  have hi' := marked_middle_is_local_edge g e he T hT hScope i
  have hj' := marked_middle_is_local_edge g e he T hT hScope j
  rw [hi, g.symm_apply_apply] at hi'
  rw [hj, g.symm_apply_apply] at hj'
  rw [hi', hj']
  have hAdj : (facetGraph K.facets).Adj (T i) (T j) := by rw [hi, hj]; exact g.map_rel_iff.mpr hab
  rcases (hT i j).mp hAdj with rfl | rfl
  · have h := (hMove (i - 1)).symm
    rwa [hex_prev_succ] at h
  · exact hMove i

theorem marked_edge_carrier_le_two [Fintype V] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (e : Finset U) (he : e ∈ faces S.facets 2) : (edgeCarrier g e).card ≤ 2 := by
  rcases hFS e he with h | h
  · rw [marked_four_edge_carrier g e he h]
  · obtain ⟨T, hT, hScope⟩ := marked_edge_cycle g e he 6 (by decide) h
    have hs : edgeCarrier g e ⊆ (T 0).val ∩ (T 2).val := fun x hx =>
      Finset.mem_inter.mpr ⟨(edgeCarrier_iff_marked_cycle g e T hScope x).mp hx 0,
        (edgeCarrier_iff_marked_cycle g e T hScope x).mp hx 2⟩
    have hc := nonadjacent_facets_inter_card_le_two K
      (fun heq => (by decide : (0 : Fin 6) ≠ 2) (T.injective heq))
      (fun heq => (by decide : ¬ ((2 : Fin 6) = cyclePred 0 ∨ (2 : Fin 6) = cycleSucc 0))
        ((hT 0 2).mp heq))
    exact (Finset.card_le_card hs).trans hc

/-- In the marked four/six setting an edge changes at a face if and only
if it has not been recovered. This includes all positions, not just some
position in an edge's surrounding cycle. -/
theorem marked_edge_changes_iff_unrecovered [Fintype V] {S : ClosedTriangulation U}
    {K : ClosedTriangulation V} (g : facetGraph S.facets ≃g facetGraph K.facets)
    (hFS : FourSix S) (hB : DualBipartite S)
    (e : Finset U) (he : e ∈ faces S.facets 2)
    {t s : ↑S.facets} (h : (facetGraph S.facets).Adj t s) (ht : e ⊆ t.val) (hs : e ⊆ s.val) :
    localImage g t e ≠ localImage g s e ↔ (edgeCarrier g e).card ≠ 2 := by
  have hec : e.card = 2 := by
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_powersetCard.mp hq).2
  refine ⟨fun hne hc => hne ((localImage_of_recovered g t hec ht hc).trans
    (localImage_of_recovered g s hec hs hc).symm), fun hc => ?_⟩
  have hSix : (incident S.facets e).card = 6 := by
    rcases hFS e he with h4 | h6
    · exact (hc (marked_four_edge_carrier g e he h4)).elim
    · exact h6
  have hCard := marked_edge_carrier_le_two g hFS e he
  by_cases hZero : (edgeCarrier g e).card = 0
  · obtain ⟨T, L, hM, hCycle, hScope⟩ := marked_zero_edge_rolling g e he hSix
      (Finset.card_eq_zero.mp hZero)
    exact local_transition_from_middle g e hec T hCycle hScope (rolling_middle_changes T L hM) h ht hs
  · have hOne : (edgeCarrier g e).card = 1 := by omega
    obtain ⟨v, T, L, _, hM, hCycle, hScope⟩ := marked_one_edge_regular_band g hB e he hSix hOne
    exact local_transition_from_middle g e hec T hCycle hScope (regular_band_middle_changes v T L hM) h ht hs

#print axioms localImage_of_star_neighbours
#print axioms marked_edge_changes_iff_unrecovered

end TruthMines.ShortLinkReconstruction
