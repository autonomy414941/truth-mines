module

public import TruthMines.ShortLinkReconstruction.MarkedCycles

/-!
# Intrinsic corner correspondences from marked facet graphs
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

theorem facet_ridge_omitted_corner (S : ClosedTriangulation U) {t s : ↑S.facets}
    (h : (facetGraph S.facets).Adj t s) :
    ∃ a : ↑t.val, t.val ∩ s.val = t.val.erase a.val := by
  let r := t.val ∩ s.val
  have hr : r ⊆ t.val := Finset.inter_subset_left
  have hc : (t.val \ r).card = 1 := by
    rw [Finset.card_sdiff_of_subset hr, S.tetCard _ t.property, show r.card = 3 from h.2]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  have hm : a ∈ t.val \ r := by simp [ha]
  have hM := Finset.mem_sdiff.mp hm
  refine ⟨⟨a, hM.1⟩, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun e => hM.2 (by
      have ea : x = a := e
      simpa only [ea] using hx), hr hx⟩
  · change (t.val.erase a).card ≤ r.card
    rw [Finset.card_erase_of_mem hM.1, S.tetCard _ t.property, show r.card = 3 from h.2]

/-- The unique neighbour through the ridge not containing the corner. -/
noncomputable def facetCornerNeighbour (S : ClosedTriangulation U) (t : ↑S.facets) (a : ↑t.val) :
    {s : ↑S.facets // (facetGraph S.facets).Adj t s} :=
  ⟨(neighbour_at_corner S t a.val a.property).choose, (neighbour_at_corner S t a.val a.property).choose_spec.1⟩

theorem facetCornerNeighbour_ridge (S : ClosedTriangulation U) (t : ↑S.facets) (a : ↑t.val) :
    t.val ∩ (facetCornerNeighbour S t a).val.val = t.val.erase a.val :=
  (neighbour_at_corner S t a.val a.property).choose_spec.2

noncomputable def facetCornerNeighbourEquiv (S : ClosedTriangulation U) (t : ↑S.facets) :
    ↑t.val ≃ {s : ↑S.facets // (facetGraph S.facets).Adj t s} :=
  Equiv.ofBijective (facetCornerNeighbour S t) (by
    constructor
    · intro a b h
      have he : t.val.erase a.val = t.val.erase b.val := by
        rw [← facetCornerNeighbour_ridge S t a, ← facetCornerNeighbour_ridge S t b, h]
      by_contra hn
      have ha : a.val ∈ t.val.erase b.val :=
        Finset.mem_erase.mpr ⟨fun h' => hn (Subtype.ext h'), a.property⟩
      rw [← he] at ha
      exact (Finset.mem_erase.mp ha).1 rfl
    · intro s
      obtain ⟨a, ha⟩ := facet_ridge_omitted_corner S s.property
      refine ⟨a, Subtype.ext ?_⟩
      exact ridge_neighbour_inj S t (facetCornerNeighbour S t a).val s.val
        (facetCornerNeighbour S t a).property s.property ((facetCornerNeighbour_ridge S t a).trans ha.symm))

def markedNeighbourEquiv {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) :
    {s : ↑S.facets // (facetGraph S.facets).Adj t s} ≃
      {s : ↑K.facets // (facetGraph K.facets).Adj (g t) s} where
  toFun v := ⟨g v.val, g.map_rel_iff.mpr v.property⟩
  invFun v := ⟨g.symm v.val, by
    have he := g.symm.map_rel_iff.mpr v.property
    simpa only [g.symm_apply_apply] using he⟩
  left_inv v := Subtype.ext (g.symm_apply_apply v.val)
  right_inv v := Subtype.ext (g.apply_symm_apply v.val)

/-- Corners correspond via their four distinct marked ridge neighbours. -/
noncomputable def canonicalCorner {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) :
    ↑t.val ≃ ↑(g t).val :=
  ((facetCornerNeighbourEquiv S t).trans (markedNeighbourEquiv g t)).trans
    (facetCornerNeighbourEquiv K (g t)).symm

theorem canonical_corner_ridge {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) {t s : ↑S.facets}
    (h : (facetGraph S.facets).Adj t s) (a : ↑t.val)
    (hr : t.val ∩ s.val = t.val.erase a.val) :
    (g t).val ∩ (g s).val = (g t).val.erase (canonicalCorner g t a).val := by
  have hN : (facetCornerNeighbour S t a).val = s :=
    ridge_neighbour_inj S t (facetCornerNeighbour S t a).val s
      (facetCornerNeighbour S t a).property h ((facetCornerNeighbour_ridge S t a).trans hr.symm)
  have he : facetCornerNeighbourEquiv K (g t) (canonicalCorner g t a) =
      markedNeighbourEquiv g t (facetCornerNeighbourEquiv S t a) := by
    simp [canonicalCorner]
  have hv : (facetCornerNeighbour K (g t) (canonicalCorner g t a)).val = g s := by
    change (facetCornerNeighbourEquiv K (g t) (canonicalCorner g t a)).val = g s
    rw [he]
    simp only [markedNeighbourEquiv, Equiv.coe_fn_mk, facetCornerNeighbourEquiv, Equiv.ofBijective_apply]
    rw [hN]
  rw [← hv]
  exact facetCornerNeighbour_ridge K (g t) (canonicalCorner g t a)

theorem facet_ridge_eq_erase_of_not_mem (S : ClosedTriangulation U) {t s : ↑S.facets}
    (h : (facetGraph S.facets).Adj t s) (a : ↑t.val) (ha : a.val ∉ s.val) :
    t.val ∩ s.val = t.val.erase a.val := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨hxT, hxS⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hxS), hxT⟩
  · rw [Finset.card_erase_of_mem a.property, S.tetCard _ t.property,
      show (t.val ∩ s.val).card = 3 from h.2]

/-- Any recovered two-vertex carrier is exactly the pair of local corner
images in any one incident marked facet. -/
theorem edgeCarrier_eq_canonical_pair [Fintype V] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (a b : ↑t.val)
    (hab : a ≠ b) (hr : (edgeCarrier g {a.val, b.val}).card = 2) :
    edgeCarrier g {a.val, b.val} = {(canonicalCorner g t a).val, (canonicalCorner g t b).val} := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    have hZ := (mem_edgeCarrier g {a.val, b.val} z).mp hz
    have hzt : z ∈ (g t).val := hZ t (by
      intro w hw
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hw :
        w = a.val ∨ w = b.val) with rfl | rfl
      · exact a.property
      · exact b.property)
    obtain ⟨c, hc⟩ := (canonicalCorner g t).surjective ⟨z, hzt⟩
    by_cases hca : c = a
    · have hzc : (canonicalCorner g t a).val = z := congrArg Subtype.val (hca ▸ hc)
      simp [hzc]
    by_cases hcb : c = b
    · have hzc : (canonicalCorner g t b).val = z := congrArg Subtype.val (hcb ▸ hc)
      simp [hzc]
    exfalso
    let s := facetCornerNeighbour S t c
    have hs := facetCornerNeighbour_ridge S t c
    have htgt := canonical_corner_ridge g s.property c hs
    have hSS : ({a.val, b.val} : Finset U) ⊆ s.val.val := by
      intro w hw
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hw :
        w = a.val ∨ w = b.val) with rfl | rfl
      · have hm : a.val ∈ t.val.erase c.val :=
          Finset.mem_erase.mpr ⟨fun h => hca (Subtype.ext h.symm), a.property⟩
        exact (Finset.mem_inter.mp (hs.symm ▸ hm)).2
      · have hm : b.val ∈ t.val.erase c.val :=
          Finset.mem_erase.mpr ⟨fun h => hcb (Subtype.ext h.symm), b.property⟩
        exact (Finset.mem_inter.mp (hs.symm ▸ hm)).2
    have hMem : z ∈ (g t).val ∩ (g s.val).val := Finset.mem_inter.mpr ⟨hzt, hZ s.val hSS⟩
    rw [htgt] at hMem
    exact (Finset.mem_erase.mp hMem).1 (congrArg Subtype.val hc).symm
  · have hN : (canonicalCorner g t a).val ≠ (canonicalCorner g t b).val :=
      fun h => hab ((canonicalCorner g t).injective (Subtype.ext h))
    simp [hN, hr]

#print axioms canonical_corner_ridge
#print axioms edgeCarrier_eq_canonical_pair

end TruthMines.ShortLinkReconstruction
