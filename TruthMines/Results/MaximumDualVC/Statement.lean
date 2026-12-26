module

public import TruthMines.Results.SharpDualVC.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statement: Sharp dual VC dimension and Radon number for maximum classes

Specification for `exists_sharp_maximum`, answering the maximum-class parts
of Open Questions 2 and 3 of Chase, Chornomaz, Hanneke, Moran and Yehudayoff
(COLT 2024).
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC

open Finset SharpDualVC

/-- In every dimension a single maximum class attains both bounds. -/
def Claim.exists_sharp_maximum : Prop :=
  ∀ d : ℕ,
    ∃ C : Finset (Finset (Fin (2 ^ (2 * d + 1)))),
      C.card = (∑ k ∈ Iic d, (2 ^ (2 * d + 1) : ℕ).choose k) ∧ C.vcDim = d ∧
        (dual C).vcDim = 2 * d + 1 ∧ radonNumber C = 2 * d + 1

end TruthMines.Results.MaximumDualVC
