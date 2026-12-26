module

public import TruthMines.Results.ComplexityRankCorners.Statement
public import TruthMines.Results.ComplexityRankValues.Statement
public import Mathlib.Data.Fintype.BigOperators

/-!
# Statements for Complexity Rank at Most Two Not Passing to Corners
-/

@[expose] public section

namespace TruthMines.Results.ComplexityRankTwoCorners

open ComplexityRankCorners ComplexityRankValues

/-- **Complexity rank at most two does not pass to corners, not even to full corners.** There is a
unital C⋆-algebra `A` of complexity rank two with a full projection `p` such that the corner `pAp`
does not have complexity rank at most two. This answers Question 6.7 of Jaime and Willett,
*Complexity rank for C⋆-algebras*, in the negative. -/
def Claim.exists_full_corner_not_complexityRankLE_two : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A) (p : A) (hp : IsStarProjection p),
    HasComplexityRank A 2 ∧ (∃ (n : ℕ) (a b : Fin n → A), ∑ i, a i * p * b i = 1) ∧
      ¬ ComplexityRankLE 2 (Corner hp)

end TruthMines.Results.ComplexityRankTwoCorners
