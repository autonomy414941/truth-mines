module

public import TruthMines.Core.FieldTheory.LinearDisjointOver

/-!
# Algebraic independence over a linearly disjoint field

The existing monomial argument, independent of any sampled approximation
hypothesis, transfers algebraic independence through linear disjointness.
-/

public section
noncomputable section

namespace TruthMines.Core.FieldTheory

variable {K E : Type} [Field K] [Field E] [Algebra K E]
  {I : Type} {y : I → E}

private theorem baseChange {A B : IntermediateField K E} (hd : A.LinearDisjoint B)
    (h : ∀ i, y i ∈ A) (hy : LinearIndependent K y) : LinearIndependent B y := by
  let b (i : I) : A := ⟨y i, h i⟩
  have hb : LinearIndependent K b := by
    apply LinearIndependent.of_comp A.val.toLinearMap
    exact hy
  exact hd.linearIndependent_left hb

/-- A linearly disjoint coefficient extension preserves algebraic independence. -/
theorem algebraicIndependent_of_disjoint {A B : IntermediateField K E} (hd : A.LinearDisjoint B)
    (h : ∀ i, y i ∈ A) (hy : AlgebraicIndependent K y) : AlgebraicIndependent B y := by
  rw [algebraicIndependent_iff_monomials] at hy ⊢
  apply baseChange hd _ hy
  intro a
  exact A.prod_mem (fun i _ => _root_.pow_mem (h i) (a i))

end TruthMines.Core.FieldTheory
