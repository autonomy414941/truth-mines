module

public import TruthMines.ShortLinkReconstruction.VertexLink

/-!
# The six degree-four vertices in a 4/6 spherical link
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.ShortLinkReconstruction

variable {X : Type*} [DecidableEq X]

private theorem filter_count_sum {A : Type*} (s : Finset A) (p : A → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

/-- Count by Euler and incidence, with no embedding or regularity
assumption besides the closed triangular surface hypotheses. -/
theorem six_four_triangle_vertices (F : Finset (Finset X)) (ht : ∀ t ∈ F, t.card = 3)
    (hR : ∀ r ∈ faces F 2, (incident F r).card = 2)
    (hEuler : (faces F 1).card + F.card = (faces F 2).card + 2)
    (hFS : ∀ x ∈ F.biUnion id,
      (F.filter fun t => x ∈ t).card = 4 ∨ (F.filter fun t => x ∈ t).card = 6) :
    ((F.biUnion id).filter fun x => (F.filter fun t => x ∈ t).card = 4).card = 6 := by
  classical
  let U := F.biUnion id
  let R := faces F 2
  let deg (x : X) := (F.filter fun t => x ∈ t).card
  let A := U.filter fun x => deg x = 4
  let B := U.filter fun x => deg x = 6
  have hVert : (faces F 1).card = U.card := by
    symm
    apply Finset.card_bij (fun x _ => ({x} : Finset X))
    · intro x hx
      obtain ⟨t, ht', hxt⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨t, ht', Finset.mem_powersetCard.mpr
        ⟨Finset.singleton_subset_iff.mpr hxt, by simp⟩⟩
    · intro x _ y _ h
      simpa using h
    · intro f hf
      obtain ⟨t, ht', hft⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hft
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      exact ⟨x, Finset.mem_biUnion.mpr ⟨t, ht', hsub (by simp [hx])⟩, hx.symm⟩
  have hEuler' : U.card + F.card = R.card + 2 := by simpa only [hVert] using hEuler
  have hfilt (t : Finset X) (hm : t ∈ F) : U.filter (· ∈ t) = t := by
    ext x
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨t, hm, h⟩, h⟩⟩
  have hSum : (∑ x ∈ U, deg x) = 3 * F.card := calc
    _ = ∑ x ∈ U, ∑ t ∈ F, if x ∈ t then 1 else 0 := by simp only [deg, filter_count_sum]
    _ = ∑ t ∈ F, (U.filter (· ∈ t)).card := by rw [Finset.sum_comm]; simp only [← filter_count_sum]
    _ = ∑ _t ∈ F, 3 := Finset.sum_congr rfl (fun t hm => by rw [hfilt t hm, ht t hm])
    _ = _ := by simp [mul_comm]
  have hPack (t : Finset X) (hm : t ∈ F) : R.filter (· ⊆ t) = t.powersetCard 2 := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfR, hs⟩ := Finset.mem_filter.mp hf
      obtain ⟨u, _, hfu⟩ := Finset.mem_biUnion.mp hfR
      exact Finset.mem_powersetCard.mpr ⟨hs, (Finset.mem_powersetCard.mp hfu).2⟩
    · intro hf
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨t, hm, hf⟩, (Finset.mem_powersetCard.mp hf).1⟩
  have hECount : 2 * R.card = 3 * F.card := calc
    _ = ∑ e ∈ R, 2 := by simp [mul_comm]
    _ = ∑ e ∈ R, (incident F e).card := Finset.sum_congr rfl (fun e hm => (hR e hm).symm)
    _ = ∑ e ∈ R, ∑ t ∈ F, if e ⊆ t then 1 else 0 := by simp only [incident, filter_count_sum]
    _ = ∑ t ∈ F, (R.filter (· ⊆ t)).card := by rw [Finset.sum_comm]; simp only [← filter_count_sum]
    _ = ∑ _t ∈ F, 3 := by
      apply Finset.sum_congr rfl
      intro t hm
      rw [hPack t hm, Finset.card_powersetCard, ht t hm]
      decide
    _ = _ := by simp [mul_comm]
  have hu : A ∪ B = U := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      exact (hFS x h).elim (fun h' => Or.inl ⟨h, h'⟩) (fun h' => Or.inr ⟨h, h'⟩)
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun x ha hb => by
    have e := (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2
    omega)
  have hCardU : U.card = A.card + B.card := by
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hCnt : (∑ x ∈ U, deg x) = 4 * A.card + 6 * B.card := calc
    _ = (∑ x ∈ A, deg x) + ∑ x ∈ B, deg x := by rw [← Finset.sum_union hd, hu]
    _ = (∑ _x ∈ A, 4) + ∑ _x ∈ B, 6 := by
      congr 1
      · exact Finset.sum_congr rfl (fun x hm => (Finset.mem_filter.mp hm).2)
      · exact Finset.sum_congr rfl (fun x hm => (Finset.mem_filter.mp hm).2)
    _ = _ := by simp [mul_comm]
  change A.card = 6
  omega

/-- A vertex of an actual 3-manifold link has the degree of its source edge. -/
theorem vertex_link_degree_eq_edge_incidence (S : ClosedTriangulation X) {x y : X}
    (hn : y ≠ x) :
    ((vertexLinkFacets S x).filter (fun t => y ∈ t)).card = (incident S.facets {x, y}).card := by
  classical
  let E := incident S.facets {x, y}
  have hEq : (vertexLinkFacets S x).filter (fun t => y ∈ t) = E.image (fun t => t.erase x) := by
    ext f
    constructor
    · intro hf
      obtain ⟨hL, hy⟩ := Finset.mem_filter.mp hf
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hL
      have hp := Finset.mem_filter.mp ht
      refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨hp.1, ?_⟩, rfl⟩
      intro a ha
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = x ∨ a = y) with rfl | rfl
      · exact hp.2 (by simp)
      · exact Finset.mem_of_mem_erase hy
    · intro hf
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
      have hp := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨hp.1, Finset.singleton_subset_iff.mpr (hp.2 (by simp))⟩, rfl⟩,
        Finset.mem_erase.mpr ⟨hn, hp.2 (by simp)⟩⟩
  rw [hEq]
  apply Finset.card_image_iff.mpr
  intro a ha b hb h
  exact erase_injective_of_mem ((Finset.mem_filter.mp ha).2 (by simp))
    ((Finset.mem_filter.mp hb).2 (by simp)) h

theorem vertex_link_six_four [Fintype X] (S : ClosedTriangulation X) (hFS : FourSix S) (x : X) :
    (((vertexLinkFacets S x).biUnion id).filter fun y =>
      (incident S.facets {x, y}).card = 4).card = 6 := by
  classical
  let F := vertexLinkFacets S x
  have hx (y : X) (hy : y ∈ F.biUnion id) : y ≠ x ∧ ({x, y} : Finset X) ∈ faces S.facets 2 := by
    obtain ⟨t, ht, hyt⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp ht
    rw [← eq] at hyt
    obtain ⟨hne, hY⟩ := Finset.mem_erase.mp hyt
    have hX : x ∈ q := (Finset.mem_filter.mp hq).2 (by simp)
    refine ⟨hne, Finset.mem_biUnion.mpr ⟨q, (Finset.mem_filter.mp hq).1, Finset.mem_powersetCard.mpr
      ⟨?_, by simp [show x ≠ y from fun e => hne e.symm]⟩⟩⟩
    intro z hz
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz :
      z = x ∨ z = y) with rfl | rfl <;> assumption
  have hR (r : Finset X) (hr : r ∈ faces F 2) : (incident F r).card = 2 := by
    obtain ⟨t, ht, htr⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hSub, hc⟩ := Finset.mem_powersetCard.mp htr
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hc
    have hp : incident F r = trianglesAtPair F a b := by
      rw [he]
      ext q
      simp [incident, trianglesAtPair, Finset.insert_subset_iff]
    rw [hp]
    exact vertexLink_pair_incidence S x a b hab
      ⟨t, Finset.mem_filter.mpr ⟨ht, hSub (by simp [he]), hSub (by simp [he])⟩⟩
  have h := six_four_triangle_vertices F (vertexLink_facet_card S x) hR (vertexLink_euler S x)
    (fun y hy => by rw [vertex_link_degree_eq_edge_incidence S (hx y hy).1]; exact hFS _ (hx y hy).2)
  convert h using 2
  ext y
  simp only [Finset.mem_filter]
  exact and_congr_right (fun hy => by rw [vertex_link_degree_eq_edge_incidence S (hx y hy).1])

#print axioms six_four_triangle_vertices
#print axioms vertex_link_six_four

end TruthMines.ShortLinkReconstruction
