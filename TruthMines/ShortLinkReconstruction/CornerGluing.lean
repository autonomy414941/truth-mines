module

public import TruthMines.ShortLinkReconstruction.CanonicalCorners

/-!
# Gluing the canonical corner maps once all edges are recovered
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

theorem recovered_corners_agree_on_ridge {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets)
    (hAll : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).card = 2)
    {s t : ↑S.facets} (h : (facetGraph S.facets).Adj s t)
    (x : U) (hxS : x ∈ s.val) (hxT : x ∈ t.val) :
    (canonicalCorner g s ⟨x, hxS⟩).val = (canonicalCorner g t ⟨x, hxT⟩).val := by
  classical
  let r := s.val ∩ t.val
  have hxR : x ∈ r := Finset.mem_inter.mpr ⟨hxS, hxT⟩
  have hc : (r.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxR, show r.card = 3 from h.2]
  obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ r.erase x := by simp [hAB]
  have hb : b ∈ r.erase x := by simp [hAB]
  have haR := Finset.mem_inter.mp (Finset.mem_erase.mp ha).2
  have hbR := Finset.mem_inter.mp (Finset.mem_erase.mp hb).2
  have pairs (y : U) (hy : y ∈ r.erase x) :
      {(canonicalCorner g s ⟨x, hxS⟩).val,
          (canonicalCorner g s ⟨y, (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1⟩).val} =
      ({(canonicalCorner g t ⟨x, hxT⟩).val,
          (canonicalCorner g t ⟨y, (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2⟩).val} : Finset V) := by
    have hyS := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1
    have hyT := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    have hF : ({x, y} : Finset U) ∈ faces S.facets 2 := by
      refine Finset.mem_biUnion.mpr ⟨s.val, s.property, Finset.mem_powersetCard.mpr ⟨?_, by simp [hxy]⟩⟩
      intro z hz
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz :
        z = x ∨ z = y) with rfl | rfl
      · exact hxS
      · exact hyS
    have hs := edgeCarrier_eq_canonical_pair g s ⟨x, hxS⟩ ⟨y, hyS⟩
      (fun e => hxy (congrArg Subtype.val e)) (hAll _ hF)
    have ht := edgeCarrier_eq_canonical_pair g t ⟨x, hxT⟩ ⟨y, hyT⟩
      (fun e => hxy (congrArg Subtype.val e)) (hAll _ hF)
    exact hs.symm.trans ht
  let z := (canonicalCorner g s ⟨x, hxS⟩).val
  let w := (canonicalCorner g t ⟨x, hxT⟩).val
  let a' := (canonicalCorner g t ⟨a, haR.2⟩).val
  let b' := (canonicalCorner g t ⟨b, hbR.2⟩).val
  have wa : z ∈ ({w, a'} : Finset V) := by
    rw [← pairs a ha]
    simp [z]
  have wb : z ∈ ({w, b'} : Finset V) := by
    rw [← pairs b hb]
    simp [z]
  simp only [Finset.mem_insert, Finset.mem_singleton] at wa wb
  rcases wa with e | ea
  · exact e
  rcases wb with e | eb
  · exact e
  · exact (hab (congrArg Subtype.val ((canonicalCorner g t).injective
      (Subtype.ext (ea.symm.trans eb))))).elim

/-- A marked facet-graph map whose edges all have a two-vertex carrier
has a unique induced vertex bijection. -/
theorem marked_lifts_of_all_edges_recovered {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets)
    (hAll : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).card = 2) :
    ∃! e : U ≃ V, ∀ t : ↑S.facets, (g t).val = t.val.map e.toEmbedding := by
  classical
  let R (x : U) : Set ↑S.facets := {t | x ∈ t.val}
  let H (x : U) : ↑(R x) → V := fun t => (canonicalCorner g t.val ⟨x, t.property⟩).val
  have hR (x : U) : ((facetGraph S.facets).induce (R x)).Connected := by
    have hEq : ({t : ↑S.facets | ({x} : Finset U) ⊆ t.val} : Set ↑S.facets) = R x := by
      ext t
      exact Finset.singleton_subset_iff
    have hh := S.vertexLinkConnected x
    change ((facetGraph S.facets).induce {t : ↑S.facets | ({x} : Finset U) ⊆ t.val}).Connected at hh
    rwa [hEq] at hh
  let seed (x : U) : ↑(R x) :=
    ⟨⟨(S.usesAll x).choose, (S.usesAll x).choose_spec.1⟩, (S.usesAll x).choose_spec.2⟩
  let f (x : U) := H x (seed x)
  have hf (x : U) (t : ↑S.facets) (ht : x ∈ t.val) :
      f x = (canonicalCorner g t ⟨x, ht⟩).val := by
    exact constant_on_connected ((facetGraph S.facets).induce (R x)) (hR x) (H x)
      (fun {a b} hab => recovered_corners_agree_on_ridge g hAll hab x a.property b.property)
      (seed x) ⟨t, ht⟩
  have hf_mem {x : U} {t : ↑S.facets} (h : x ∈ t.val) : f x ∈ (g t).val := by
    rw [hf x t h]
    exact (canonicalCorner g t ⟨x, h⟩).property
  have target_closed (x : U) (a b : ↑K.facets) (hadj : (facetGraph K.facets).Adj a b)
      (hb : f x ∈ b.val) (hS : x ∈ (g.symm a).val) : x ∈ (g.symm b).val := by
    by_contra hNo
    have har := g.symm.map_rel_iff.mpr hadj
    have hr := facet_ridge_eq_erase_of_not_mem S har ⟨x, hS⟩ hNo
    have hh := canonical_corner_ridge g har ⟨x, hS⟩ hr
    rw [← hf x (g.symm a) hS] at hh
    have hm : f x ∈ (g (g.symm a)).val ∩ (g (g.symm b)).val :=
      Finset.mem_inter.mpr ⟨hf_mem hS, by simpa using hb⟩
    rw [hh] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  have hf_mem_iff (x : U) (t : ↑S.facets) : f x ∈ (g t).val ↔ x ∈ t.val := by
    refine ⟨fun h => ?_, fun h => hf_mem h⟩
    let Q : Set ↑K.facets := {a | f x ∈ a.val}
    let d : ↑Q := ⟨g (seed x).val, hf_mem (seed x).property⟩
    let u : ↑Q := ⟨g t, h⟩
    let J := (facetGraph K.facets).induce Q
    have conn : J.Connected := by
      have hEq : ({t : ↑K.facets | ({f x} : Finset V) ⊆ t.val} : Set ↑K.facets) = Q := by
        ext t
        exact Finset.singleton_subset_iff
      have hh := K.vertexLinkConnected (f x)
      change ((facetGraph K.facets).induce {t : ↑K.facets | ({f x} : Finset V) ⊆ t.val}).Connected at hh
      rwa [hEq] at hh
    let obs (a : ↑Q) : Prop := x ∈ (g.symm a.val).val
    have step ⦃a b : ↑Q⦄ (ab : J.Adj a b) : obs a = obs b :=
      propext ⟨target_closed x a.val b.val ab b.property,
        target_closed x b.val a.val ab.symm a.property⟩
    have hsrc : obs d := by
      change x ∈ (g.symm (g (seed x).val)).val
      rw [g.symm_apply_apply]
      exact (seed x).property
    have htgt : obs u := (constant_on_connected J conn obs step d u) ▸ hsrc
    simpa [obs, u] using htgt
  have hi : Function.Injective f := by
    intro a b hab
    let t := (seed a).val
    have ha : a ∈ t.val := (seed a).property
    have hb : b ∈ t.val := (hf_mem_iff b t).mp (hab ▸ hf_mem ha)
    rw [hf a t ha, hf b t hb] at hab
    exact congrArg Subtype.val ((canonicalCorner g t).injective (Subtype.ext hab))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨w, hw, hwy⟩ := K.usesAll y
    let t : ↑S.facets := g.symm ⟨w, hw⟩
    have hy : y ∈ (g t).val := by simpa [t] using hwy
    obtain ⟨x, hx⟩ := (canonicalCorner g t).surjective ⟨y, hy⟩
    exact ⟨x.val, (hf x.val t x.property).trans (congrArg Subtype.val hx)⟩
  let e := Equiv.ofBijective f ⟨hi, hs⟩
  refine ⟨e, fun t => ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hxy⟩ := hs y
      exact Finset.mem_map.mpr ⟨x, (hf_mem_iff x t).mp (hxy.symm ▸ hy), hxy⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp hy
      have hxy' : f x = y := hxy
      exact hxy' ▸ hf_mem hx
  · intro E hE
    ext x
    let t := (seed x).val
    let a : ↑t.val := ⟨x, (seed x).property⟩
    let s := facetCornerNeighbour S t a
    have hr := facetCornerNeighbour_ridge S t a
    have htgt := canonical_corner_ridge g s.property a hr
    have hxNo : x ∉ s.val.val := by
      intro hx
      have hx' : x ∈ t.val ∩ s.val.val := Finset.mem_inter.mpr ⟨a.property, hx⟩
      rw [hr] at hx'
      exact (Finset.mem_erase.mp hx').1 rfl
    have hEt : E x ∈ (g t).val := by
      rw [hE t]
      exact Finset.mem_map.mpr ⟨x, a.property, rfl⟩
    have hENo : E x ∉ (g s.val).val := by
      rw [hE s.val]
      intro hx
      obtain ⟨z, hz, eq⟩ := Finset.mem_map.mp hx
      exact hxNo (E.injective eq ▸ hz)
    have hOrd : E x = (canonicalCorner g t a).val := by
      by_contra hn
      have hm : E x ∈ (g t).val.erase (canonicalCorner g t a).val :=
        Finset.mem_erase.mpr ⟨hn, hEt⟩
      rw [← htgt] at hm
      exact hENo (Finset.mem_inter.mp hm).2
    exact hOrd.trans (hf x t a.property).symm

#print axioms recovered_corners_agree_on_ridge
#print axioms marked_lifts_of_all_edges_recovered

end TruthMines.ShortLinkReconstruction
