module

public import TruthMines.ShortLinkReconstruction.MarkedCycles
public import TruthMines.ShortLinkReconstruction.SphericalBandCuts
public import TruthMines.ShortLinkReconstruction.SphericalDualTrees

/-!
# The one-carrier local geometry of actual marked six-link edges
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem dual_bipartite_transport {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (h : DualBipartite S) : DualBipartite K := by
  obtain ⟨side, hb⟩ := h
  exact ⟨side ∘ g.symm, fun {_ _} h' => hb (g.symm.map_rel_iff.mpr h')⟩

omit [Fintype V] in
theorem finset_erase_inter (v : V) (s t : Finset V) :
    s.erase v ∩ t.erase v = (s ∩ t).erase v := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_erase]
  tauto

/-- A marked six-link edge with precisely one target carrier is locally the
regular band in the corresponding actual vertex link. Its two middle labels
cannot persist between consecutive tetrahedra. -/
theorem marked_one_edge_regular_band {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hB : DualBipartite S) (e : Finset U)
    (he : e ∈ faces S.facets 2) (hcount : (incident S.facets e).card = 6)
    (hone : (edgeCarrier g e).card = 1) :
    ∃ (v : V) (T : Fin 6 ↪ ↑K.facets) (L : Fin 6 ↪ V),
      edgeCarrier g e = {v} ∧
      (∀ i, (T i).val.erase v = (bandFace (bandType 0) i).map L) ∧
      (∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1) ∧
      ∀ t : ↑K.facets, t ∈ Set.range T ↔ e ⊆ (g.symm t).val := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
  obtain ⟨T, hT, hScope⟩ := marked_edge_cycle g e he 6 (by decide) hcount
  simp only [cycle_succ_six, cycle_pred_six] at hT
  have hV (i : Fin 6) : v ∈ (T i).val :=
    (edgeCarrier_iff_marked_cycle g e T hScope v).mp (by simp [hv]) i
  let J := vertexLinkGraphIso K v
  let W (i : Fin 6) := J ⟨T i, Finset.singleton_subset_iff.mpr (hV i)⟩
  have hW (i : Fin 6) : (W i).val = (T i).val.erase v := rfl
  have hWI : Function.Injective W := fun _ _ h =>
    T.injective (congrArg Subtype.val (J.injective h))
  have hWs (i : Fin 6) : (triangleDual (vertexLinkFacets K v)).Adj (W i) (W (i + 1)) :=
    J.map_rel_iff.mpr ((hT i (i + 1)).mpr (Or.inr rfl))
  have hFar (i j : Fin 6) (hn : i ≠ j) (hs : j ≠ i + 1) (hp : j ≠ i - 1) :
      ((W i).val ∩ (W j).val).card ≤ 1 := by
    have hIn : ((T i).val ∩ (T j).val).card ≤ 2 :=
      nonadjacent_facets_inter_card_le_two K (fun e => hn (T.injective e))
        (fun h => ((hT i j).mp h).elim hp hs)
    rw [hW, hW, finset_erase_inter, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hV i, hV j⟩)]
    omega
  have hNo (x : V) : ¬ ∀ i, x ∈ (W i).val := by
    intro h
    have hx : x ∈ edgeCarrier g e := (edgeCarrier_iff_marked_cycle g e T hScope x).mpr
      (fun i => Finset.mem_of_mem_erase (hW i ▸ h i))
    have hne := (Finset.mem_erase.mp (hW 0 ▸ h 0)).1
    rw [hv, Finset.mem_singleton] at hx
    exact hne hx
  obtain ⟨k, d, L, hM⟩ := canonical_band_normal_form (fun i => (W i).val)
    (fun i => vertexLink_facet_card K v _ (W i).property) (fun i => (hWs i).2) hFar hNo
  obtain ⟨c, hc⟩ := dual_bipartite_transport g hB
  let cL (z : ↑(vertexLinkFacets K v)) := c (J.symm z).val
  have hCL (a b : ↑(vertexLinkFacets K v)) (hab : (triangleDual (vertexLinkFacets K v)).Adj a b) :
      cL a ≠ cL b := hc (J.symm.map_rel_iff.mpr hab)
  obtain ⟨P, _, hA, hTree⟩ := exists_vertexLink_dualTree K v
  have hReg := spherical_bipartite_band_regular (vertexLink_facet_card K v)
      (vertexLink_pair_incidence K v) P hA hTree
      (T := fun i => W (i + d)) (fun _ _ hh => (hexShift d).injective (hWI hh))
      (l := L) k hM (fun i => by rw [hex_shift_next]; exact hWs (i + d)) cL hCL
  rw [hReg] at hM
  let T' := (hexShift d).toEmbedding.trans T
  refine ⟨v, T', L, hv, fun i => (hW (i + d)).symm.trans (hM i), ?_, ?_⟩
  · intro i j
    change (facetGraph K.facets).Adj (T (i + d)) (T (j + d)) ↔ _
    rw [hT, ← hex_shift_prev, ← hex_shift_next]
    constructor
    · intro h
      exact h.imp (fun e => (hexShift d).injective e) (fun e => (hexShift d).injective e)
    · intro h
      exact h.imp (congrArg (fun x => x + d)) (congrArg (fun x => x + d))
  · intro t
    rw [← hScope]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + d, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (hexShift d).surjective i
      exact ⟨j, by change T (j + d) = T i; exact congrArg T hj⟩

omit [Fintype V] in
/-- In a one-carrier marked hexagon the two common local corner labels
change across every step, as seen by intersecting its consecutive ridges. -/
theorem regular_band_middle_changes {K : ClosedTriangulation V} (v : V)
    (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hMap : ∀ i, (T i).val.erase v = (bandFace (bandType 0) i).map L)
    (i : Fin 6) :
    let middle (j : Fin 6) :=
      ((T (j - 1)).val ∩ (T j).val) ∩ ((T j).val ∩ (T (j + 1)).val)
    middle i ≠ middle (i + 1) := by
  intro middle h
  have hR (j : Fin 6) : (middle j).erase v = (bandMiddle (bandType 0) j).map L := by
    change (((T (j - 1)).val ∩ (T j).val) ∩ ((T j).val ∩ (T (j + 1)).val)).erase v = _
    simp only [← finset_erase_inter, hMap, finset_map_inter_relabel, bandMiddle, bandRidge, hex_prev_succ]
  have hEq := congrArg (fun Q : Finset V => Q.erase v) h
  change (middle i).erase v = (middle (i + 1)).erase v at hEq
  rw [hR, hR, Finset.map_inj] at hEq
  have hNon : ∀ j : Fin 6, (bandMiddle (bandType 0) j).Nonempty := by decide
  have hDis := band_type_zero_productive i
  rw [← hEq] at hDis
  obtain ⟨a, ha⟩ := hNon i
  exact Finset.disjoint_left.mp hDis ha ha

#print axioms marked_one_edge_regular_band
#print axioms regular_band_middle_changes

end TruthMines.ShortLinkReconstruction
