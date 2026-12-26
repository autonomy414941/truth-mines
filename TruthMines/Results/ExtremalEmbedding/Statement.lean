module

public import TruthMines.Results.IntersectionEmbedding.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statement: No dimension bound for extremal or maximum extensions

Specification for `exists_unbounded_cost`, answering Open Question 1 of
Chase, Chornomaz, Hanneke, Moran and Yehudayoff (COLT 2024).
-/

@[expose] public section

namespace TruthMines.Results.ExtremalEmbedding

open Finset IntersectionEmbedding

/-- For every k there is a finite intersection-closed class of VC dimension
at most three such that every extremal or maximum superclass has VC dimension
at least k. The two alternatives express equality in Pajor's and in
Sauer–Shelah's inequalities, respectively. -/
def Claim.exists_unbounded_cost : Prop :=
  ∀ k : ℕ,
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (C : Finset (Finset X)),
      IntersectionClosed C ∧ univ ∈ C ∧ C.vcDim ≤ 3 ∧
        ∀ D, C ⊆ D →
          (D.card = D.shatterer.card ∨ D.card = ∑ j ∈ Iic D.vcDim, (Fintype.card X).choose j) →
            k ≤ D.vcDim

end TruthMines.Results.ExtremalEmbedding
