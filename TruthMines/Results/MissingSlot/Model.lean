module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import TruthMines.Results.MissingSlot.Statement

/-!
# A missing candidate among s + 1 possible proposals

In a promised input each of s rows owns a different candidate.
The only winning proposal is the omitted candidate. On a failure the
student is told the owner's row and sees all witnesses for that row.
The public table is visible from the start. This is the disjoint-disjunction
search game from the accompanying note, restricted to permutation inputs.
-/

@[expose] public section


set_option autoImplicit false

namespace TruthMines.Results.MissingSlot

open Finset
open scoped Classical

variable {s : ℕ} {X W Ω : Type}

/-- A fixed proposal order, including the exhaustive upper bound. -/
def fixedOrder (o : Order s) : Student s X W where
  next i _ _ := o.symm i
  rank _ _ := o
  plays _ _ _ := rfl

end TruthMines.Results.MissingSlot
