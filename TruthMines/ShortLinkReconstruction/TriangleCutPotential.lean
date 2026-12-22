module

public import TruthMines.ShortLinkReconstruction.DualTreeCount
public import TruthMines.ShortLinkReconstruction.TreePotential

/-!
# A triangular loop in a spherical vertex link is a mod-two dual cut
-/

@[expose] public section

open Sym2
open scoped BigOperators

namespace TruthMines.ShortLinkReconstruction

variable {X : Type*} [DecidableEq X]

private theorem boundaryWeight_card (F : Finset (Finset X)) {x y : X} (hne : x ≠ y) :
    (∑ f ∈ F, boundaryContribution f x y) =
      ((trianglesAtPair F x y).card : ZMod 2) := by
  classical
  simp only [boundaryContribution, Finset.mem_erase]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp [trianglesAtPair, Ne.symm hne]

private theorem add_self_zero_two (z : ZMod 2) : z + z = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem bit_eq (z : ZMod 2) : (if z = 1 then (1 : ZMod 2) else 0) = z := by
  fin_cases z
  · change (if (0 : ZMod 2) = 1 then 1 else 0) = 0
    simp
  · change (if (1 : ZMod 2) = 1 then 1 else 0) = 1
    simp

private noncomputable def chooseTriangles (F : Finset (Finset X))
    (p : ↑F → ZMod 2) : Finset (Finset X) := by
  classical
  exact F.filter fun f => ∃ hf : f ∈ F, p ⟨f, hf⟩ = 1

private theorem chooseTriangles_subset (F : Finset (Finset X)) (p : ↑F → ZMod 2) :
    chooseTriangles F p ⊆ F := by
  classical
  exact Finset.filter_subset _ _

private theorem mem_chooseTriangles {F : Finset (Finset X)} (p : ↑F → ZMod 2)
    (t : ↑F) : t.val ∈ chooseTriangles F p ↔ p t = 1 := by
  classical
  change t.val ∈ F.filter (fun f => ∃ hf : f ∈ F, p ⟨f, hf⟩ = 1) ↔ p t = 1
  constructor
  · intro h
    obtain ⟨_, _, h⟩ := Finset.mem_filter.mp h
    exact h
  · intro h
    exact Finset.mem_filter.mpr ⟨t.property, t.property, h⟩

private theorem selected_pair_weight {F : Finset (Finset X)}
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (p : ↑F → ZMod 2) {a b : ↑F} (hab : a ≠ b) {x y : X} (hxy : x ≠ y)
    (hr : a.val ∩ b.val = {x, y}) :
    (∑ f ∈ chooseTriangles F p, boundaryContribution f x y) = p a + p b := by
  classical
  let R := chooseTriangles F p
  have hFilter : trianglesAtPair R x y = (trianglesAtPair F x y).filter (fun t => t ∈ R) := by
    ext t
    simp only [trianglesAtPair, Finset.mem_filter]
    constructor
    · rintro ⟨hR, hx, hy⟩
      exact ⟨⟨chooseTriangles_subset F p hR, hx, hy⟩, hR⟩
    · rintro ⟨⟨_, hx, hy⟩, hR⟩
      exact ⟨hR, hx, hy⟩
  have hc (A : Finset (Finset X)) : (A.card : ZMod 2) = ∑ _f ∈ A, (1 : ZMod 2) := by simp
  have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  change (∑ f ∈ R, boundaryContribution f x y) = _
  rw [boundaryWeight_card R hxy, hc, hFilter, shared_pair_incidence F htwo hab hxy hr,
    Finset.sum_filter, Finset.sum_insert (show a.val ∉ ({b.val} : Finset (Finset X)) by simp [hne]),
    Finset.sum_singleton]
  simp [R, mem_chooseTriangles, bit_eq]

private def toggleTriangle (R : Finset (Finset X)) (C : Finset X) : Finset (Finset X) :=
  if C ∈ R then R.erase C else insert C R

private theorem toggleTriangle_mem {R : Finset (Finset X)} {C f : Finset X}
    (hf : f ∈ toggleTriangle R C) : f = C ∨ f ∈ R := by
  by_cases h : C ∈ R
  · exact Or.inr (Finset.mem_erase.mp (by simpa [toggleTriangle, h] using hf)).2
  · simpa [toggleTriangle, h] using hf

private theorem toggleTriangle_weight (R : Finset (Finset X)) (C : Finset X) (x y : X) :
    (∑ f ∈ toggleTriangle R C, boundaryContribution f x y) =
      (∑ f ∈ R, boundaryContribution f x y) + boundaryContribution C x y := by
  classical
  by_cases h : C ∈ R
  · have hSum := Finset.sum_erase_add R (fun f => boundaryContribution f x y) h
    simp only [toggleTriangle, h, ite_true]
    rw [← hSum, add_assoc, add_self_zero_two, add_zero]
  · simp only [toggleTriangle, h, ite_false, Finset.sum_insert h]
    exact add_comm _ _

private theorem weight_single_pair {C : Finset X} {x y : X} (hxy : x ≠ y) :
    (if ({x, y} : Finset X) ⊆ C then (1 : ZMod 2) else 0) = boundaryContribution C x y := by
  have hp : ({x, y} : Finset X) ⊆ C ↔ x ∈ C ∧ y ∈ C := by
    constructor
    · exact fun h => ⟨h (by simp), h (by simp)⟩
    · rintro ⟨hx, hy⟩ a h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
  simp [hp, boundaryContribution, Finset.mem_erase, Ne.symm hxy]

/-- An edge-triangle drawn in the primal graph (not necessarily a facet)
defines an exact mod-two crossing weight on the dual of a spherical link. -/
theorem triangle_cut_potential_of_dualTree [Fintype X]
    (F : Finset (Finset X)) (ht : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (P : SimpleGraph X) (hA : P.IsAcyclic) (hTree : (dualOutside F P).IsTree)
    (C : Finset X) (hC : C.card = 3)
    (hEdges : ∀ x y, x ∈ C → y ∈ C → x ≠ y → (primalGraph F).Adj x y) :
    ∃ p : ↑F → ZMod 2,
      ∀ a b, (triangleDual F).Adj a b →
        p a + p b = if a.val ∩ b.val ⊆ C then 1 else 0 := by
  classical
  let D := dualOutside F P
  have hT : D.IsTree := hTree
  let w (e : Sym2 ↑F) : ZMod 2 := if ridgeOfDualEdge F e ⊆ C then 1 else 0
  obtain ⟨r⟩ := hT.nonempty
  let p := treePotential D w r
  let R := chooseTriangles F p
  let Q := toggleTriangle R C
  have hQtri : ∀ f ∈ Q, f.card = 3 := by
    intro f hf
    rcases toggleTriangle_mem hf with rfl | h
    · exact hC
    · exact ht _ (chooseTriangles_subset F p h)
  have leP : cutBoundaryGraph Q ≤ P := by
    intro x y hE
    have hxy := hE.ne
    have nz : (∑ f ∈ Q, boundaryContribution f x y) ≠ 0 := hE
    have ex : (trianglesAtPair F x y).Nonempty := by
      by_contra hh
      apply nz
      apply Finset.sum_eq_zero
      intro f hf
      by_cases he : x ∈ f ∧ y ∈ f.erase x
      · exfalso
        have hy : y ∈ f := (Finset.mem_erase.mp he.2).2
        apply hh
        rcases toggleTriangle_mem hf with rfl | h
        · exact (hEdges x y he.1 hy hxy).2
        · exact ⟨f, Finset.mem_filter.mpr ⟨chooseTriangles_subset F p h, he.1, hy⟩⟩
      · unfold boundaryContribution
        split
        · rename_i yes; exact (he yes).elim
        · rfl
    obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp (htwo x y hxy ex)
    have ha := Finset.mem_filter.mp (show a ∈ trianglesAtPair F x y by simp [hEq])
    have hb := Finset.mem_filter.mp (show b ∈ trianglesAtPair F x y by simp [hEq])
    let a' : ↑F := ⟨a, ha.1⟩
    let b' : ↑F := ⟨b, hb.1⟩
    have hne : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
    have hr : a'.val ∩ b'.val = {x, y} := triangle_inter_pair ht hne hxy ha.2 hb.2
    by_contra hnot
    have hAdj : D.Adj a' b' := by
      refine ⟨⟨hne, by rw [hr]; simp [hxy]⟩, ?_⟩
      rintro ⟨j, k, e, hh⟩
      exact hnot (pair_graph_adj (hr.symm.trans hh) e)
    have hP : p a' + p b' = boundaryContribution C x y := by
      change treePotential D w r a' + treePotential D w r b' = _
      rw [treePotential_adj D hT w r hAdj]
      change (if a'.val ∩ b'.val ⊆ C then 1 else 0) = _
      rw [hr]
      exact weight_single_pair hxy
    apply nz
    rw [toggleTriangle_weight R C x y, selected_pair_weight htwo p hne hxy hr, hP, add_self_zero_two]
  have hCutZero : ∀ ⦃x y⦄, ¬ (cutBoundaryGraph Q).Adj x y :=
    even_forest_edgeless _ (SimpleGraph.IsAcyclic.anti leP hA) (cut_boundary_graph_even Q hQtri)
  refine ⟨p, fun a b hab => ?_⟩
  change (triangleDual F).Adj a b at hab
  obtain ⟨x, y, hxy, hr⟩ := Finset.card_eq_two.mp hab.2
  have hZero : (∑ f ∈ Q, boundaryContribution f x y) = 0 := by
    by_contra h
    exact hCutZero (show (cutBoundaryGraph Q).Adj x y from h)
  change (∑ f ∈ toggleTriangle R C, boundaryContribution f x y) = 0 at hZero
  rw [toggleTriangle_weight, selected_pair_weight htwo p hab.1 hxy hr] at hZero
  rw [hr, weight_single_pair hxy]
  have hc := congrArg (fun z : ZMod 2 => z + boundaryContribution C x y) hZero
  simpa [add_assoc, add_self_zero_two] using hc

#print axioms triangle_cut_potential_of_dualTree

end TruthMines.ShortLinkReconstruction
