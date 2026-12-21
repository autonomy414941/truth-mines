module

public import TruthMines.ShortLinkReconstruction.RollingDoubleVisit
public import TruthMines.ShortLinkReconstruction.CanonicalCorners

/-!
# A zero-carrier rolling interface forces a radial change
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

/-- At most one of the two radial edges from the ends of a rolling edge
to the shared rim vertex can have a nonempty carrier. -/
theorem rolling_radial_one_zero {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (a b x : U) (hab : a ≠ b)
    (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    (hScope : ∀ t : ↑K.facets, t ∈ Set.range T ↔ ({a, b} : Finset U) ⊆ (g.symm t).val)
    (i : Fin 6)
    (hx : x ∈ (g.symm (T i)).val ∩ (g.symm (T (i + 1))).val) (hxe : x ∉ ({a, b} : Finset U)) :
    edgeCarrier g {x, a} = ∅ ∨ edgeCarrier g {x, b} = ∅ := by
  classical
  by_contra! h
  have he : ({a, b} : Finset U).card = 2 := by simp [hab]
  obtain ⟨u, w, k, hu, hw, hUout, hWout, hU, _, hK, hK'⟩ :=
    rolling_radial_cut_match g hFS he T L hM hT hScope i x a hx hxe (by simp)
      h.1
  obtain ⟨u', w', k', hu', hw', hUout', hWout', hU', _, hK₁, hK₁'⟩ :=
    rolling_radial_cut_match g hFS he T L hM hT hScope i x b hx hxe (by simp)
      h.2
  have hn : u ≠ u' := by
    intro eq
    apply hUout
    apply (hScope u).mpr
    intro y hy
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hy :
      y = a ∨ y = b) with hya | hyb
    · exact hya.symm ▸ hU (by simp)
    · have hm : b ∈ (g.symm u').val := hU' (by simp)
      exact hyb.symm ▸ (show b ∈ (g.symm u).val from eq.symm ▸ hm)
  obtain ⟨c, hc⟩ := rolling_outside_ridge_is_port K T L hM hT i u hUout hu
  obtain ⟨d, hd⟩ := rolling_outside_ridge_is_port K T L hM hT (i + 1) w hWout hw
  obtain ⟨c', hc'⟩ := rolling_outside_ridge_is_port K T L hM hT i u' hUout' hu'
  obtain ⟨d', hd'⟩ := rolling_outside_ridge_is_port K T L hM hT (i + 1) w' hWout' hw'
  have hnc : c ≠ c' := fun h => hn (ridge_neighbour_inj K (T i) u u' hu hu' (by rw [hc, hc', h]))
  rw [hc, finset_map_subset_relabel] at hK
  rw [hd, finset_map_subset_relabel] at hK'
  rw [hc', finset_map_subset_relabel] at hK₁
  rw [hd', finset_map_subset_relabel] at hK₁'
  exact rolling_adjacent_at_most_one_common_cut_color i c d c' d' hnc k k' hK hK' hK₁ hK₁'

/-- Within a rolling strip, if one radial edge is carried, the omitted
corner opposite it is matched across the two consecutive facets. -/
theorem rolling_carried_radial_fixes_corner {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (a b x : U) (hab : a ≠ b)
    (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    (hScope : ∀ t : ↑K.facets, t ∈ Set.range T ↔ ({a, b} : Finset U) ⊆ (g.symm t).val)
    (i : Fin 6)
    (hx : x ∈ (g.symm (T i)).val ∩ (g.symm (T (i + 1))).val) (hxe : x ∉ ({a, b} : Finset U))
    (hC : (edgeCarrier g {x, a}).Nonempty)
    (hb : b ∈ (g.symm (T i)).val) (hb' : b ∈ (g.symm (T (i + 1))).val) :
    (canonicalCorner g (g.symm (T i)) ⟨b, hb⟩).val =
      (canonicalCorner g (g.symm (T (i + 1))) ⟨b, hb'⟩).val := by
  classical
  have he : ({a, b} : Finset U).card = 2 := by simp [hab]
  obtain ⟨u, w, k, hu, hw, hUout, hWout, hU, hW, hK, hK'⟩ :=
    rolling_radial_cut_match g hFS he T L hM hT hScope i x a hx hxe (by simp) hC
  obtain ⟨c, hc⟩ := rolling_outside_ridge_is_port K T L hM hT i u hUout hu
  obtain ⟨d, hd⟩ := rolling_outside_ridge_is_port K T L hM hT (i + 1) w hWout hw
  rw [hc, finset_map_subset_relabel] at hK
  rw [hd, finset_map_subset_relabel] at hK'
  let o := if c then i + 2 else i + 3
  let o' := if d then (i + 1) + 2 else (i + 1) + 3
  have hh : o = o' := rolling_adjacent_same_cut_color_omit i c d k hK hK'
  have hfu {s : ↑K.facets} (hs : s ∉ Set.range T)
      (hr : ({x, a} : Finset U) ⊆ (g.symm s).val) : b ∉ (g.symm s).val := by
    intro hbs
    apply hs
    apply (hScope s).mpr
    intro y hy
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hy :
      y = a ∨ y = b) with rfl | rfl
    · exact hr (by simp)
    · exact hbs
  have hu' := g.symm.map_rel_iff.mpr hu
  have hw' := g.symm.map_rel_iff.mpr hw
  have hS := canonical_corner_ridge g hu' ⟨b, hb⟩
    (facet_ridge_eq_erase_of_not_mem S hu' ⟨b, hb⟩ (hfu hUout hU))
  have hS' := canonical_corner_ridge g hw' ⟨b, hb'⟩
    (facet_ridge_eq_erase_of_not_mem S hw' ⟨b, hb'⟩ (hfu hWout hW))
  let c0 := (canonicalCorner g (g.symm (T i)) ⟨b, hb⟩).val
  let c1 := (canonicalCorner g (g.symm (T (i + 1))) ⟨b, hb'⟩).val
  change (g (g.symm (T i))).val ∩ (g (g.symm u)).val =
    (g (g.symm (T i))).val.erase c0 at hS
  change (g (g.symm (T (i + 1)))).val ∩ (g (g.symm w)).val =
    (g (g.symm (T (i + 1)))).val.erase c1 at hS'
  rw [g.apply_symm_apply, g.apply_symm_apply] at hS hS'
  have hMem0 : c0 ∈ (T i).val := by
    have h : c0 ∈ (g (g.symm (T i))).val := (canonicalCorner g (g.symm (T i)) ⟨b, hb⟩).property
    rwa [g.apply_symm_apply] at h
  have hMem1 : c1 ∈ (T (i + 1)).val := by
    have h : c1 ∈ (g (g.symm (T (i + 1)))).val :=
      (canonicalCorner g (g.symm (T (i + 1))) ⟨b, hb'⟩).property
    rwa [g.apply_symm_apply] at h
  have eq0 : (T i).val.erase (L o) = (T i).val.erase c0 := by
    rw [← hS, hc]
    change (T i).val.erase (L o) = ((rollingFacet i).erase o).map L
    rw [hM, Finset.map_erase]
  have eq1 : (T (i + 1)).val.erase (L o') = (T (i + 1)).val.erase c1 := by
    rw [← hS', hd]
    change (T (i + 1)).val.erase (L o') = ((rollingFacet (i + 1)).erase o').map L
    rw [hM, Finset.map_erase]
  have eq_value (A : Finset V) (p q : V) (hq : q ∈ A) (he : A.erase p = A.erase q) : p = q := by
    by_contra h
    have hin : q ∈ A.erase p := Finset.mem_erase.mpr ⟨fun e => h e.symm, hq⟩
    rw [he] at hin
    exact (Finset.mem_erase.mp hin).1 rfl
  exact (eq_value _ _ _ hMem0 eq0).symm.trans ((congrArg L hh).trans (eq_value _ _ _ hMem1 eq1))

#print axioms rolling_radial_one_zero
#print axioms rolling_carried_radial_fixes_corner

end TruthMines.ShortLinkReconstruction
