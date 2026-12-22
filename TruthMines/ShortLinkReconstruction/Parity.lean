module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ZMod.Basic

/-!
# The forest step of spherical cut parity
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

/-- A nonempty even edge set cannot be supported on a finite forest.
Applied to an induced cut in a dual model, this gives the primal tree contradiction. -/
theorem even_forest_edgeless {X : Type*} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (heven : ∀ x, Even (G.degree x)) :
    ∀ ⦃a b⦄, ¬ G.Adj a b := by
  classical
  intro a b hab
  let C := G.connectedComponentMk a
  have ha : a ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hb : b ∈ C.supp := C.mem_supp_of_adj_mem_supp ha hab
  let _ : Fintype C := Fintype.ofFinite C
  have : Nontrivial C := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h =>
    hab.ne (congrArg Subtype.val h)⟩⟩
  have hT : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, hG.induce C.supp⟩
  obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨w, hw, hwuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hd : G.degree v.val = 1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨w.val, hw, ?_⟩
    intro y e
    let y' : C := ⟨y, C.mem_supp_of_adj_mem_supp v.property e⟩
    exact congrArg Subtype.val (hwuniq y' e)
  have h1 := heven v.val
  rw [hd] at h1
  exact (by decide : ¬ Even (1 : ℕ)) h1

open scoped BigOperators

/-- Contribution of one unoriented face to its mod-two edge boundary. -/
def boundaryContribution {X : Type*} [DecidableEq X] (f : Finset X) (x y : X) : ZMod 2 :=
  if x ∈ f ∧ y ∈ f.erase x then 1 else 0

/-- A triangle contributes either zero or two incident boundary edges at x. -/
theorem boundary_contribution_even {X : Type*} [Fintype X] [DecidableEq X]
    (f : Finset X) (hf : f.card = 3) (x : X) :
    (∑ y : X, boundaryContribution f x y) = 0 := by
  classical
  by_cases hx : x ∈ f
  · simp only [boundaryContribution, hx, true_and]
    rw [← Finset.sum_filter]
    have hmem : Finset.univ.filter (fun y => y ∈ f.erase x) = f.erase x := by
      ext y
      simp
    rw [hmem, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx, hf]
    decide
  · simp [boundaryContribution, hx]

/-- The edge boundary of any mod-two union of triangles is even at each vertex.
No topological hypotheses or orientability enter the count. -/
theorem triangle_boundary_even {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset (Finset X)) (hF : ∀ f ∈ F, f.card = 3) (x : X) :
    (∑ y : X, ∑ f ∈ F, boundaryContribution f x y) = 0 := by
  classical
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun f hf => boundary_contribution_even f (hF f hf) x)

#print axioms even_forest_edgeless
#print axioms triangle_boundary_even

end TruthMines.ShortLinkReconstruction
