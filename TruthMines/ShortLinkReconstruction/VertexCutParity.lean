module

public import TruthMines.ShortLinkReconstruction.TriangleCutPotential
public import TruthMines.ShortLinkReconstruction.SphericalDualTrees
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Cut parity for a cyclic sequence carried by a vertex
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.ShortLinkReconstruction

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
private theorem pair_in_link_of_ridge (K : ClosedTriangulation X) (v x y : X)
    (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v)
    (hr : ({v, x, y} : Finset X) ∈ faces K.facets 3) :
    (primalGraph (vertexLinkFacets K v)).Adj x y := by
  obtain ⟨t, ht, htr⟩ := Finset.mem_biUnion.mp hr
  have hsub := (Finset.mem_powersetCard.mp htr).1
  have hvt : v ∈ t := hsub (by simp)
  have hthat : t ∈ incident K.facets {v} :=
    Finset.mem_filter.mpr ⟨ht, Finset.singleton_subset_iff.mpr hvt⟩
  have hL : t.erase v ∈ vertexLinkFacets K v :=
    Finset.mem_image.mpr ⟨t, hthat, rfl⟩
  exact ⟨hxy, ⟨t.erase v, Finset.mem_filter.mpr
    ⟨hL, Finset.mem_erase.mpr ⟨hx, hsub (by simp)⟩,
      Finset.mem_erase.mpr ⟨hy, hsub (by simp)⟩⟩⟩⟩

/-- A facet cycle all of whose tetrahedra contain one vertex crosses the
boundary of any four-set with all four triangular faces an even number of times.
The four-set itself need not be a tetrahedron. -/
theorem carried_cycle_tetra_boundary_even {I : Type*} [Fintype I]
    (K : ClosedTriangulation X) (M : Finset X) (hM : M.card = 4)
    (hMfaces : ∀ r : Finset X, r ⊆ M → r.card = 3 → r ∈ faces K.facets 3)
    (s : I ≃ I) (T : I → ↑K.facets)
    (hStep : ∀ i, (facetGraph K.facets).Adj (T i) (T (s i)))
    (v : X) (hCarrier : ∀ i, v ∈ (T i).val) :
    (∑ i : I, if (T i).val ∩ (T (s i)).val ⊆ M then (1 : ZMod 2) else 0) = 0 := by
  classical
  by_cases hvM : v ∈ M
  · let C := M.erase v
    have hC : C.card = 3 := by
      dsimp [C]
      rw [Finset.card_erase_of_mem hvM, hM]
    have hE (x y : X) (hx : x ∈ C) (hy : y ∈ C) (hn : x ≠ y) :
        (primalGraph (vertexLinkFacets K v)).Adj x y := by
      obtain ⟨hx', hxm⟩ := Finset.mem_erase.mp hx
      obtain ⟨hy', hym⟩ := Finset.mem_erase.mp hy
      apply pair_in_link_of_ridge K v x y hn hx' hy'
      apply hMfaces
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · simp [Ne.symm hx', Ne.symm hy', hn]
    obtain ⟨P, _, hA, hTree⟩ := exists_vertexLink_dualTree K v
    obtain ⟨p, hp⟩ := triangle_cut_potential_of_dualTree (vertexLinkFacets K v)
      (vertexLink_facet_card K v) (vertexLink_pair_incidence K v) P hA hTree C hC hE
    let e := vertexLinkGraphIso K v
    let l (i : I) := e ⟨T i, Finset.singleton_subset_iff.mpr (hCarrier i)⟩
    have hAdj (i : I) : (triangleDual (vertexLinkFacets K v)).Adj (l i) (l (s i)) :=
      e.map_rel_iff.mpr (hStep i)
    have rEq (i : I) : (l i).val ∩ (l (s i)).val = ((T i).val ∩ (T (s i)).val).erase v := by
      change (T i).val.erase v ∩ (T (s i)).val.erase v = _
      ext a
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    have rSub (i : I) : (l i).val ∩ (l (s i)).val ⊆ C ↔ (T i).val ∩ (T (s i)).val ⊆ M := by
      rw [rEq]
      constructor
      · intro h x hx
        by_cases hxe : x = v
        · simpa [hxe] using hvM
        · exact Finset.mem_of_mem_erase (h (Finset.mem_erase.mpr ⟨hxe, hx⟩))
      · intro h x hx
        obtain ⟨hn, he⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hn, h he⟩
    calc
      _ = ∑ i : I, (p (l i) + p (l (s i))) := by
        apply Finset.sum_congr rfl
        intro i _
        have he := hp (l i) (l (s i)) (hAdj i)
        simpa only [rSub i] using he.symm
      _ = 0 := by
        rw [Finset.sum_add_distrib, Equiv.sum_comp s (fun i => p (l i)), ← two_mul]
        simp [show (2 : ZMod 2) = 0 by decide]
  · apply Finset.sum_eq_zero
    intro i _
    have hnot : ¬ (T i).val ∩ (T (s i)).val ⊆ M :=
      fun hs => hvM (hs (Finset.mem_inter.mpr ⟨hCarrier i, hCarrier (s i)⟩))
    simp [hnot]

#print axioms carried_cycle_tetra_boundary_even

end TruthMines.ShortLinkReconstruction
