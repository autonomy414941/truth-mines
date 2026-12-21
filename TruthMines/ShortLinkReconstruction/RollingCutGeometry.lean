module

public import TruthMines.ShortLinkReconstruction.BandTransport
public import TruthMines.ShortLinkReconstruction.MarkedCycles
public import TruthMines.ShortLinkReconstruction.VertexCutParity

/-!
# Exact cut geometry of a carrier-zero rolling hexagon
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

/-- The four-set defining one tetrahedral boundary in the rolling cut. -/
def rollingBoundary (k : Fin 3) : Finset (Fin 6) :=
  let i : Fin 6 := ⟨k.val, k.isLt.trans (by decide)⟩
  Finset.univ \ {i, i + 3}

/-- The two exposed ridges in a rolling tetrahedron. -/
def rollingPort (i : Fin 6) (b : Bool) : Finset (Fin 6) :=
  (rollingFacet i).erase (if b then i + 2 else i + 3)

theorem rolling_boundary_card : ∀ k : Fin 3, (rollingBoundary k).card = 4 := by decide

theorem rolling_boundary_ridge_support : ∀ k : Fin 3,
    ∀ r ∈ (rollingBoundary k).powersetCard 3, ∃ i : Fin 6, r ⊆ rollingFacet i := by decide

theorem rolling_no_internal_cut : ∀ i : Fin 6, ∀ k : Fin 3,
    ¬ rollingFacet i ∩ rollingFacet (i - 1) ⊆ rollingBoundary k ∧
    ¬ rollingFacet i ∩ rollingFacet (i + 1) ⊆ rollingBoundary k := by decide

theorem rolling_ridge_roles : ∀ i : Fin 6, ∀ r ∈ (rollingFacet i).powersetCard 3,
    r = rollingFacet i ∩ rollingFacet (i - 1) ∨
    r = rollingFacet i ∩ rollingFacet (i + 1) ∨ ∃ b : Bool, r = rollingPort i b := by decide

theorem rolling_port_has_boundary : ∀ i : Fin 6, ∀ b : Bool,
    ∃ k : Fin 3, rollingPort i b ⊆ rollingBoundary k := by decide

theorem rolling_distinct_ports_distinct_boundaries : ∀ i : Fin 6, ∀ b c : Bool, b ≠ c →
    ∀ k : Fin 3, rollingPort i b ⊆ rollingBoundary k → ¬ rollingPort i c ⊆ rollingBoundary k := by decide

theorem rolling_adjacent_at_most_one_common_cut_color : ∀ i : Fin 6, ∀ b c b' c' : Bool, b ≠ b' →
    ∀ k k' : Fin 3, rollingPort i b ⊆ rollingBoundary k → rollingPort (i + 1) c ⊆ rollingBoundary k →
      rollingPort i b' ⊆ rollingBoundary k' → ¬ rollingPort (i + 1) c' ⊆ rollingBoundary k' := by
  decide

/-- Every exposed label belongs to a different diameter class than a
different exposed label on one of the two consecutive tetrahedra. -/
theorem rolling_adjacent_same_cut_color_omit : ∀ i : Fin 6, ∀ b c : Bool, ∀ k : Fin 3,
    rollingPort i b ⊆ rollingBoundary k → rollingPort (i + 1) c ⊆ rollingBoundary k →
      (if b then i + 2 else i + 3) = if c then (i + 1) + 2 else (i + 1) + 3 := by decide

variable {V : Type*} [DecidableEq V]

/-- The two endpoints of a dual edge are all tetrahedra through its ridge. -/
theorem facet_dual_incident_ridge (K : ClosedTriangulation V) {a b : ↑K.facets}
    (hab : (facetGraph K.facets).Adj a b) (t : ↑K.facets) (hr : a.val ∩ b.val ⊆ t.val) :
    t = a ∨ t = b := by
  by_cases h : t = a
  · exact Or.inl h
  right
  have hne : a ≠ t := fun e => h e.symm
  have hsub : a.val ∩ b.val ⊆ a.val ∩ t.val := fun x hx =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hr hx⟩
  have he : a.val ∩ b.val = a.val ∩ t.val :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [show (a.val ∩ b.val).card = 3 from hab.2]
      exact distinct_facets_inter_card_le_three K hne)
  exact ridge_neighbour_inj K a t b ⟨hne, he ▸ hab.2⟩ hab he.symm

theorem rolling_boundary_actual_faces (K : ClosedTriangulation V)
    (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L) (k : Fin 3) :
    ∀ r : Finset V, r ⊆ (rollingBoundary k).map L → r.card = 3 → r ∈ faces K.facets 3 := by
  intro r hr hrc
  have h : r ∈ ((rollingBoundary k).map L).powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hr, hrc⟩
  rw [Finset.powersetCard_map] at h
  obtain ⟨q, hq, he⟩ := Finset.mem_map.mp h
  obtain ⟨i, hi⟩ := rolling_boundary_ridge_support k q hq
  refine Finset.mem_biUnion.mpr ⟨(T i).val, (T i).property, Finset.mem_powersetCard.mpr ⟨?_, hrc⟩⟩
  rw [← he, hM]
  exact (finset_map_subset_relabel L _ _).mpr hi

/-- A target boundary crossing must leave or enter the rolling strip. -/
theorem rolling_crossing_has_one_inside (K : ClosedTriangulation V)
    (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    {a b : ↑K.facets} (hab : (facetGraph K.facets).Adj a b)
    (k : Fin 3) (hr : a.val ∩ b.val ⊆ (rollingBoundary k).map L) :
    (a ∈ Set.range T ∧ b ∉ Set.range T) ∨ (b ∈ Set.range T ∧ a ∉ Set.range T) := by
  have h : a.val ∩ b.val ∈ ((rollingBoundary k).map L).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨hr, hab.2⟩
  rw [Finset.powersetCard_map] at h
  obtain ⟨q, hq, he⟩ := Finset.mem_map.mp h
  obtain ⟨i, hi⟩ := rolling_boundary_ridge_support k q hq
  have hs : a.val ∩ b.val ⊆ (T i).val := by
    rw [← he, hM]
    exact (finset_map_subset_relabel L _ _).mpr hi
  have one := facet_dual_incident_ridge K hab (T i) hs
  have notBoth : ¬ (a ∈ Set.range T ∧ b ∈ Set.range T) := by
    rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    rcases (hT i j).mp hab with rfl | rfl
    · rw [hM, hM, finset_map_inter_relabel, finset_map_subset_relabel] at hr
      exact (rolling_no_internal_cut i k).1 hr
    · rw [hM, hM, finset_map_inter_relabel, finset_map_subset_relabel] at hr
      exact (rolling_no_internal_cut i k).2 hr
  rcases one with ha | hb
  · exact Or.inl ⟨⟨i, ha⟩, fun e => notBoth ⟨⟨i, ha⟩, e⟩⟩
  · exact Or.inr ⟨⟨i, hb⟩, fun e => notBoth ⟨e, ⟨i, hb⟩⟩⟩

/-- An adjacency from a rolling tetrahedron to outside the strip crosses
one of its two exposed ridges. -/
theorem rolling_outside_ridge_is_port (K : ClosedTriangulation V)
    (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    (i : Fin 6) (b : ↑K.facets) (hb : b ∉ Set.range T)
    (ha : (facetGraph K.facets).Adj (T i) b) :
    ∃ c : Bool, (T i).val ∩ b.val = (rollingPort i c).map L := by
  have h : (T i).val ∩ b.val ∈ ((T i).val.powersetCard 3) :=
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, ha.2⟩
  rw [hM, Finset.powersetCard_map] at h
  obtain ⟨q, hq, eq⟩ := Finset.mem_map.mp h
  have hQ : (T i).val ∩ b.val = q.map L := by
    change q.map L = (rollingFacet i).map L ∩ b.val at eq
    rw [hM]
    exact eq.symm
  rcases rolling_ridge_roles i q hq with h | h | ⟨c, h⟩
  · have he : (T i).val ∩ b.val = (T i).val ∩ (T (i - 1)).val := by
      rw [hQ, h, hM, hM, finset_map_inter_relabel]
    have e := ridge_neighbour_inj K (T i) b (T (i - 1)) ha ((hT i _).mpr (Or.inl rfl)) he
    exact (hb ⟨i - 1, e.symm⟩).elim
  · have he : (T i).val ∩ b.val = (T i).val ∩ (T (i + 1)).val := by
      rw [hQ, h, hM, hM, finset_map_inter_relabel]
    have e := ridge_neighbour_inj K (T i) b (T (i + 1)) ha ((hT i _).mpr (Or.inr rfl)) he
    exact (hb ⟨i + 1, e.symm⟩).elim
  · exact ⟨c, hQ.trans (by rw [h])⟩

/-- Two different neighbours outside the strip use different boundary
spheres, since their exposed ridges differ. -/
theorem rolling_two_crossings_distinct (K : ClosedTriangulation V)
    (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    (i : Fin 6) {a b : ↑K.facets} (ha : a ∉ Set.range T) (hb : b ∉ Set.range T)
    (hA : (facetGraph K.facets).Adj (T i) a) (hB : (facetGraph K.facets).Adj (T i) b)
    (hne : a ≠ b) :
    ∃ k : Fin 3, (T i).val ∩ a.val ⊆ (rollingBoundary k).map L ∧
      ¬ (T i).val ∩ b.val ⊆ (rollingBoundary k).map L := by
  obtain ⟨c, hc⟩ := rolling_outside_ridge_is_port K T L hM hT i a ha hA
  obtain ⟨d, hd⟩ := rolling_outside_ridge_is_port K T L hM hT i b hb hB
  have hcd : c ≠ d := fun h => hne (ridge_neighbour_inj K (T i) a b hA hB (by rw [hc, hd, h]))
  obtain ⟨k, hk⟩ := rolling_port_has_boundary i c
  refine ⟨k, ?_, ?_⟩
  · rw [hc, finset_map_subset_relabel]
    exact hk
  · rw [hd, finset_map_subset_relabel]
    exact rolling_distinct_ports_distinct_boundaries i c d hcd k hk

#print axioms rolling_crossing_has_one_inside
#print axioms rolling_outside_ridge_is_port
#print axioms rolling_two_crossings_distinct

end TruthMines.ShortLinkReconstruction
