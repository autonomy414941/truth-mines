module

public import TruthMines.ShortLinkReconstruction.BandComplement
public import TruthMines.ShortLinkReconstruction.CanonicalCorners
public import TruthMines.ShortLinkReconstruction.FacialComplement
public import TruthMines.ShortLinkReconstruction.MarkedCarrierOne

/-!
# An anchored vertex cannot support an unrecovered carried edge
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

/-- When the canonical corner of a vertex persists throughout its source
star, the matched star is the full vertex star in the target. -/
theorem anchored_vertex_scope {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (x : U) (v : V)
    (hAnchor : ∀ t : ↑S.facets, ∀ hx : x ∈ t.val, (canonicalCorner g t ⟨x, hx⟩).val = v)
    (t : ↑S.facets) : x ∈ t.val ↔ v ∈ (g t).val := by
  have inside (t : ↑S.facets) (h : x ∈ t.val) : v ∈ (g t).val := by
    rw [← hAnchor t h]
    exact (canonicalCorner g t ⟨x, h⟩).property
  refine ⟨inside t, fun h => ?_⟩
  let R : Set ↑K.facets := {a | ({v} : Finset V) ⊆ a.val}
  let G := (facetGraph K.facets).induce R
  have hConn : G.Connected := K.vertexLinkConnected v
  let Obs (a : ↑R) : Prop := x ∈ (g.symm a.val).val
  have next {a b : ↑R} (ha : G.Adj a b) (hSrc : Obs a) : Obs b := by
    by_contra hn
    have hadj : (facetGraph S.facets).Adj (g.symm a.val) (g.symm b.val) := g.symm.map_rel_iff.mpr ha
    have hr := facet_ridge_eq_erase_of_not_mem S hadj ⟨x, hSrc⟩ hn
    have hh := canonical_corner_ridge g hadj ⟨x, hSrc⟩ hr
    rw [hAnchor, g.apply_symm_apply, g.apply_symm_apply] at hh
    have hm : v ∈ a.val.val ∩ b.val.val := Finset.mem_inter.mpr
      ⟨Finset.singleton_subset_iff.mp a.property, Finset.singleton_subset_iff.mp b.property⟩
    rw [hh] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  have obsStep ⦃a b : ↑R⦄ (ha : G.Adj a b) : Obs a = Obs b :=
    propext ⟨next ha, next ha.symm⟩
  obtain ⟨s, hs, hXs⟩ := S.usesAll x
  let a : ↑S.facets := ⟨s, hs⟩
  let a' : ↑R := ⟨g a, Finset.singleton_subset_iff.mpr (inside a hXs)⟩
  let t' : ↑R := ⟨g t, Finset.singleton_subset_iff.mpr h⟩
  have hObs : Obs a' := by
    change x ∈ (g.symm (g a)).val
    rw [g.symm_apply_apply]
    exact hXs
  have hn : Obs t' := (constant_on_connected G hConn Obs obsStep a' t') ▸ hObs
  change x ∈ (g.symm (g t)).val at hn
  simpa only [g.symm_apply_apply] using hn

/-- Restriction of a marked dual isomorphism to two matched vertex stars. -/
def anchored_star_graph_iso {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (x : U) (v : V)
    (hScope : ∀ t : ↑S.facets, x ∈ t.val ↔ v ∈ (g t).val) :
    (facetGraph S.facets).induce {t | ({x} : Finset U) ⊆ t.val} ≃g
      (facetGraph K.facets).induce {t | ({v} : Finset V) ⊆ t.val} where
  toEquiv :=
    { toFun t := ⟨g t.val, Finset.singleton_subset_iff.mpr
        ((hScope t.val).mp (Finset.singleton_subset_iff.mp t.property))⟩
      invFun t := ⟨g.symm t.val, Finset.singleton_subset_iff.mpr ((hScope (g.symm t.val)).mpr (by
        rw [g.apply_symm_apply]
        exact Finset.singleton_subset_iff.mp t.property))⟩
      left_inv t := Subtype.ext (g.symm_apply_apply t.val)
      right_inv t := Subtype.ext (g.apply_symm_apply t.val) }
  map_rel_iff' := g.map_rel_iff

/-- A topology-free contradiction for the anchored singleton step.
A facial source cycle has connected complement; the one-carrier target
band has disconnected complement. -/
theorem anchored_edge_not_one [Fintype U] [Fintype V]
    {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (x y : U) (hxy : y ≠ x) (he : ({x, y} : Finset U) ∈ faces S.facets 2)
    (v : V) (hAnchor : ∀ t : ↑S.facets, ∀ hx : x ∈ t.val, (canonicalCorner g t ⟨x, hx⟩).val = v) :
    (edgeCarrier g {x, y}).card ≠ 1 := by
  classical
  intro hone
  have hSix : (incident S.facets {x, y}).card = 6 := by
    rcases hFS {x, y} he with h4 | h6
    · have h := marked_four_edge_carrier g _ he h4
      omega
    · exact h6
  obtain ⟨w, T, L, hCar, hM, hT, hScope⟩ := marked_one_edge_regular_band g hB {x, y} he hSix hone
  have hV : v ∈ edgeCarrier g {x, y} := (mem_edgeCarrier g _ v).mpr (fun t ht => by
    have hxt : x ∈ t.val := ht (by simp)
    rw [← hAnchor t hxt]
    exact (canonicalCorner g t ⟨x, hxt⟩).property)
  rw [hCar, Finset.mem_singleton] at hV
  subst w
  let JS := vertexLinkGraphIso S x
  let JK := vertexLinkGraphIso K v
  let M := anchored_star_graph_iso g x v (anchored_vertex_scope g x v hAnchor)
  let A := (JS.symm.trans M).trans JK
  have hTv (i : Fin 6) : v ∈ (T i).val :=
    (edgeCarrier_iff_marked_cycle g {x, y} T hScope v).mp (by simp [hCar]) i
  let W (i : Fin 6) := JK ⟨T i, Finset.singleton_subset_iff.mpr (hTv i)⟩
  have hWMap (i : Fin 6) : (W i).val = (bandFace (bandType 0) i).map L := hM i
  have hWAdj (i j : Fin 6) : (triangleDual (vertexLinkFacets K v)).Adj (W i) (W j) ↔
      j = i - 1 ∨ j = i + 1 := JK.map_rel_iff.trans (hT i j)
  have loopIff (r : ↑(vertexLinkFacets K v)) : r ∈ Set.range W ↔ y ∈ (A.symm r).val := by
    let tK := (JK.symm r).val
    let t := g.symm tK
    have hA : (A.symm r).val = t.val.erase x := rfl
    have hX : x ∈ t.val := by
      change x ∈ (M.symm (JK.symm r)).val.val
      exact Finset.singleton_subset_iff.mp (M.symm (JK.symm r)).property
    have hW (i : Fin 6) : tK = T i ↔ r = W i := by
      constructor
      · intro h
        have heq : JK.symm r = ⟨T i, Finset.singleton_subset_iff.mpr (hTv i)⟩ := Subtype.ext h
        exact (JK.apply_symm_apply r).symm.trans (congrArg JK heq)
      · intro h
        change (JK.symm r).val = T i
        rw [h]
        change (JK.symm (JK ⟨T i, _⟩)).val = T i
        rw [JK.symm_apply_apply]
    have hLoop : r ∈ Set.range W ↔ tK ∈ Set.range T := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, ((hW i).mpr hi.symm).symm⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, ((hW i).mp hi.symm).symm⟩
    rw [hLoop, hScope, hA, Finset.mem_erase]
    refine ⟨fun h => ⟨hxy, h (by simp)⟩, ?_⟩
    intro h z hz
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz :
      z = x ∨ z = y) with rfl | rfl
    · exact hX
    · exact h.2
  let RS := {q : ↑(vertexLinkFacets S x) | y ∉ q.val}
  let RK := (Set.range W)ᶜ
  let J : (triangleDual (vertexLinkFacets S x)).induce RS ≃g
      (triangleDual (vertexLinkFacets K v)).induce RK :=
    { toEquiv :=
        { toFun := fun q => ⟨A q.val, fun h => q.property (by
            have he := (loopIff (A q.val)).mp h
            rwa [A.symm_apply_apply] at he)⟩
          invFun := fun q => ⟨A.symm q.val, fun h => q.property ((loopIff q.val).mpr h)⟩
          left_inv := fun q => Subtype.ext (A.symm_apply_apply q.val)
          right_inv := fun q => Subtype.ext (A.apply_symm_apply q.val) }
      map_rel_iff' := A.map_rel_iff }
  have hConn := facial_dual_complement_connected (vertexLink_facet_card S x)
    (vertexLink_pair_incidence S x) (vertexLink_dual_connected S x) y
  have hContr : ((triangleDual (vertexLinkFacets K v)).induce RK).Connected := J.connected_iff.mp hConn
  obtain ⟨P, _, hP, hTree⟩ := exists_vertexLink_dualTree K v
  exact regular_band_complement_disconnected (vertexLink_facet_card K v) (vertexLink_pair_incidence K v)
    P hP hTree W L hWMap hWAdj hContr

#print axioms anchored_vertex_scope
#print axioms anchored_edge_not_one

end TruthMines.ShortLinkReconstruction
