/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TruthMines.Results.SymmetricDesign81163.Foundations

/-!
# Open Frontier Questions on Symmetric `2-(81, 16, 3)` Designs (Triplanes of Order `13`)

Settled prime-order and group-order restrictions live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SymmetricDesign81163

/-- Open existence question for a symmetric `2-(81, 16, 3)` design (a triplane of order
`k - λ = 13`), compatible with the Bruck–Ryser–Chowla theorem since `13 = 2^2 + 3^2`. -/
def SymmetricDesign81163Existence : Prop :=
  Nonempty (Triplane81163 (Fin 81) (Fin 81))

/-- Open question asking whether a symmetric `2-(81, 16, 3)` design can admit an automorphism of
order `5` (which must fix uniquely one point and uniquely one block). -/
def SymmetricDesign81163Order5AutomorphismExistence : Prop :=
  ∃ (D : Triplane81163 (Fin 81) (Fin 81)) (α : DesignAutomorphism D),
    orderOf α = 5

end TruthMines.SymmetricDesign81163
