module

public import TruthMines.ShortLinkReconstruction.Parity
public import Mathlib.Tactic.FinCases

/-!
# The primal graph of a triangle cut
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

open scoped BigOperators

private theorem boundaryContribution_symm {X : Type*} [DecidableEq X]
    (f : Finset X) (x y : X) :
    boundaryContribution f x y = boundaryContribution f y x := by
  by_cases h : x = y
  · subst y; rfl
  · have h' : y ≠ x := fun hy => h hy.symm
    simp [boundaryContribution, Finset.mem_erase, h, h', and_comm]

/-- The edges with odd incidence in the given finite family of faces. -/
def cutBoundaryGraph {X : Type*} [DecidableEq X]
    (F : Finset (Finset X)) : SimpleGraph X where
  Adj x y := (∑ f ∈ F, boundaryContribution f x y) ≠ 0
  symm := ⟨by
    intro x y h
    simpa only [boundaryContribution_symm _ y x] using h⟩
  loopless := ⟨by
    intro x
    simp [boundaryContribution]⟩

instance {X : Type*} [DecidableEq X] (F : Finset (Finset X)) :
    DecidableRel (cutBoundaryGraph F).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ (0 : ZMod 2)))

/-- The exact primal cut graph of a mod-two union of triangles has even
degree at each vertex. -/
theorem cut_boundary_graph_even {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset (Finset X)) (hF : ∀ f ∈ F, f.card = 3) (x : X) :
    Even ((cutBoundaryGraph F).degree x) := by
  let G := cutBoundaryGraph F
  have lit (y : X) :
      (if G.Adj x y then (1 : ZMod 2) else 0) = ∑ f ∈ F, boundaryContribution f x y := by
    change (if (∑ f ∈ F, boundaryContribution f x y) ≠ 0 then (1 : ZMod 2) else 0) = _
    generalize he : (∑ f ∈ F, boundaryContribution f x y) = w
    fin_cases w
    · change (if (0 : ZMod 2) ≠ 0 then 1 else 0) = 0
      simp
    · change (if (1 : ZMod 2) ≠ 0 then 1 else 0) = 1
      simp
  have cardMem : Finset.univ.filter (fun y : X => G.Adj x y) = G.neighborFinset x := by
    ext y
    simp
  have hz : ((G.degree x : ℕ) : ZMod 2) = 0 := by
    calc
      ((G.degree x : ℕ) : ZMod 2) = ∑ y : X, if G.Adj x y then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_filter, cardMem, Finset.sum_const, nsmul_eq_mul,
          G.card_neighborFinset_eq_degree, mul_one]
      _ = 0 := by simp_rw [lit]; exact triangle_boundary_even F hF x
  have hm : G.degree x % 2 = 0 := by
    simpa [ZMod.val_natCast] using congrArg ZMod.val hz
  exact even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hm)

#print axioms cut_boundary_graph_even

end TruthMines.ShortLinkReconstruction
