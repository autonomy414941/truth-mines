module

public import TruthMines.ShortLinkReconstruction.ShortCycleFacts

/-!
# Applying the cycle coordinates to marked edge stars
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

/-- The common target vertices of all matched source facets through an edge. -/
noncomputable def edgeCarrier [Fintype V] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∀ t : ↑S.facets, e ⊆ t.val → v ∈ (g t).val

theorem mem_edgeCarrier [Fintype V] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U) (v : V) :
    v ∈ edgeCarrier g e ↔ ∀ t : ↑S.facets, e ⊆ t.val → v ∈ (g t).val := by
  classical
  simp only [edgeCarrier, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A marked star retains its full induced cycle, not just its consecutive
adjacencies. The range characterization lets one subsequently use its full
carrier hypothesis. -/
theorem marked_edge_cycle {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U) (he : e ∈ faces S.facets 2)
    (n : ℕ) (hn : 3 ≤ n) (hcount : (incident S.facets e).card = n) :
    ∃ T : Fin n ↪ ↑K.facets,
      (∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = cyclePred i ∨ j = cycleSucc i) ∧
      ∀ t : ↑K.facets, t ∈ Set.range T ↔ e ⊆ (g.symm t).val := by
  classical
  let R : Set ↑S.facets := {t | e ⊆ t.val}
  let G := (facetGraph S.facets).induce R
  let rf : ↑R ≃ ↑(incident S.facets e) :=
    { toFun := fun t => ⟨t.val.val, Finset.mem_filter.mpr ⟨t.val.property, t.property⟩⟩
      invFun := fun t => ⟨⟨t.val, (Finset.mem_filter.mp t.property).1⟩, (Finset.mem_filter.mp t.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype ↑R := Fintype.ofFinite _
  have hN : Fintype.card ↑R = n := by
    have h := Fintype.card_congr rf
    simpa only [Fintype.card_coe, hcount] using h
  have hc : G.Connected := S.edgeLinkConnected e he
  have hec : e.card = 2 := by
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_powersetCard.mp h).2
  have hMax ⦃a b c d : ↑R⦄ (hne : b ≠ c) (hb : G.Adj a b) (hc' : G.Adj a c)
      (hd : G.Adj a d) : d = b ∨ d = c := by
    have hh := edge_star_max_two S e hec a.val b.val c.val d.val a.property b.property
      c.property d.property (fun h => hne (Subtype.ext h)) hb hc' hd
    exact hh.imp Subtype.ext Subtype.ext
  have hD (a : ↑R) : ∃ b c : ↑R, b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧
      ∀ d, G.Adj a d → d = b ∨ d = c := by
    obtain ⟨b, hb, c, hc', hne, hadj, hadj'⟩ := edge_star_two S e hec a.val a.property
    let b' : ↑R := ⟨b, hb⟩
    let c' : ↑R := ⟨c, hc'⟩
    have hne' : b' ≠ c' := fun h => hne (congrArg Subtype.val h)
    exact ⟨b', c', hne', hadj, hadj', fun _ h => hMax hne' hadj hadj' h⟩
  have hE := finite_connected_degree_two_coordinates G hc hD
  rw [hN] at hE
  obtain ⟨E, Eadj⟩ := hE
  let rv : ↑R ↪ ↑S.facets := ⟨Subtype.val, Subtype.val_injective⟩
  let T := (E.toEmbedding.trans rv).trans g.toEquiv.toEmbedding
  have hT i : T i = g (E i).val := rfl
  refine ⟨T, ?_, ?_⟩
  · intro i j
    have ep : G.Adj (E i) (E (cyclePred i)) := by
      apply SimpleGraph.Adj.symm
      simpa only [cycleSucc_cyclePred] using Eadj (cyclePred i)
    constructor
    · intro ht
      have hh : G.Adj (E i) (E j) := by
        change (facetGraph S.facets).Adj (E i).val (E j).val
        exact g.map_rel_iff.mp (by simpa only [hT] using ht)
      rcases hMax (fun h => cycle_neighbours_distinct hn i (E.injective h)) ep (Eadj i) hh with h | h
      · exact Or.inl (E.injective h)
      · exact Or.inr (E.injective h)
    · intro hj
      rw [hT, hT]
      apply g.map_rel_iff.mpr
      rcases hj with rfl | rfl
      · exact ep
      · exact Eadj i
  · intro t
    constructor
    · rintro ⟨i, rfl⟩
      rw [hT, g.symm_apply_apply]
      exact (E i).property
    · intro ht
      obtain ⟨i, hi⟩ := E.surjective ⟨g.symm t, ht⟩
      exact ⟨i, by rw [hT, hi]; exact g.apply_symm_apply t⟩

/-- Common labels can be tested in the indexed cycle, without going back
to the source star. -/
theorem edgeCarrier_iff_marked_cycle [Fintype V] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U) {I : Type*}
    (T : I → ↑K.facets) (hScope : ∀ t : ↑K.facets, t ∈ Set.range T ↔ e ⊆ (g.symm t).val)
    (v : V) : v ∈ edgeCarrier g e ↔ ∀ i, v ∈ (T i).val := by
  rw [mem_edgeCarrier]
  constructor
  · intro h i
    have hI := (hScope (T i)).mp ⟨i, rfl⟩
    simpa using h (g.symm (T i)) hI
  · intro h t ht
    have ha : e ⊆ (g.symm (g t)).val := by simpa using ht
    obtain ⟨i, hi⟩ := (hScope (g t)).mpr ha
    exact hi ▸ h i

theorem distinct_facets_inter_card_le_three (K : ClosedTriangulation V)
    {s t : ↑K.facets} (hne : s ≠ t) : (s.val ∩ t.val).card ≤ 3 := by
  by_contra! h
  have eq : s.val ∩ t.val = s.val := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
    rw [K.tetCard _ s.property]
    omega)
  have hsub : s.val ⊆ t.val := by rw [← eq]; exact Finset.inter_subset_right
  exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by
    rw [K.tetCard _ s.property, K.tetCard _ t.property])))

theorem nonadjacent_facets_inter_card_le_two (K : ClosedTriangulation V)
    {s t : ↑K.facets} (hne : s ≠ t) (hno : ¬ (facetGraph K.facets).Adj s t) :
    (s.val ∩ t.val).card ≤ 2 := by
  have h := distinct_facets_inter_card_le_three K hne
  by_contra! hb
  exact hno ⟨hne, by omega⟩

theorem cycle_succ_four : ∀ i : Fin 4, cycleSucc i = i + 1 := by decide
theorem cycle_succ_six : ∀ i : Fin 6, cycleSucc i = i + 1 := by decide
theorem cycle_pred_six : ∀ i : Fin 6, cyclePred i = i - 1 := by decide

/-- Four-link edges are recovered by every marked comparison. -/
theorem marked_four_edge_carrier [Fintype V] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U)
    (he : e ∈ faces S.facets 2) (hcount : (incident S.facets e).card = 4) :
    (edgeCarrier g e).card = 2 := by
  classical
  obtain ⟨T, ht, hScope⟩ := marked_edge_cycle g e he 4 (by decide) hcount
  have heq : edgeCarrier g e = (T 0).val.filter (fun v => ∀ i, v ∈ (T i).val) := by
    ext v
    rw [edgeCarrier_iff_marked_cycle g e T hScope, Finset.mem_filter]
    exact ⟨fun h => ⟨h 0, h⟩, fun h => h.2⟩
  rw [heq]
  apply chordless_square_carrier_two (fun i => (T i).val) (fun i => K.tetCard _ (T i).property)
  · intro i
    exact ((ht i (i + 1)).mpr (Or.inr (cycle_succ_four i).symm)).2
  · exact nonadjacent_facets_inter_card_le_two K
      (fun h => (by decide : (0 : Fin 4) ≠ 2) (T.injective h))
      (fun h => (by decide : ¬ ((2 : Fin 4) = cyclePred 0 ∨ (2 : Fin 4) = cycleSucc 0))
        ((ht 0 2).mp h))

/-- The rolling normal form applies to any uncarried marked six-link edge. -/
theorem marked_zero_edge_rolling [Fintype V] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U)
    (he : e ∈ faces S.facets 2) (hcount : (incident S.facets e).card = 6)
    (hzero : edgeCarrier g e = ∅) :
    ∃ (T : Fin 6 ↪ ↑K.facets) (L : Fin 6 ↪ V),
      (∀ i, (T i).val = (rollingFacet i).map L) ∧
      (∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1) ∧
      ∀ t : ↑K.facets, t ∈ Set.range T ↔ e ⊆ (g.symm t).val := by
  classical
  obtain ⟨T, ht, hScope⟩ := marked_edge_cycle g e he 6 (by decide) hcount
  simp only [cycle_pred_six, cycle_succ_six] at ht
  have hFar (i j : Fin 6) (hn : i ≠ j) (hp : j ≠ i + 1) (hm : j ≠ i - 1) :
      ((T i).val ∩ (T j).val).card ≤ 2 :=
    nonadjacent_facets_inter_card_le_two K (fun h => hn (T.injective h))
      (fun h => ((ht i j).mp h).elim hm hp)
  have hNo (v : V) : ¬ ∀ i, v ∈ (T i).val := by
    intro hh
    have hv := (edgeCarrier_iff_marked_cycle g e T hScope v).mpr hh
    simp [hzero] at hv
  obtain ⟨L, hL⟩ := carrier_zero_relabels_rolling (fun i => (T i).val)
    (fun i => K.tetCard _ (T i).property) (fun i => ((ht i (i + 1)).mpr (Or.inr rfl)).2) hFar hNo
  exact ⟨T, L, hL, ht, hScope⟩

#print axioms marked_edge_cycle
#print axioms marked_four_edge_carrier
#print axioms marked_zero_edge_rolling

end TruthMines.ShortLinkReconstruction
