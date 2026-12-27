module

public import TruthMines.Results.WeylBlackLens.Statement.Exterior

/-!
# Rod rigidity from the classical five-dimensional vacuum Weyl equations
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

/-- Every regular one-horizon vacuum Weyl exterior with
finitely many axes has one of the two indicated full rod diagrams.
In particular its horizon determinant is 1 or 0, excluding every
L(p,q) with p ≥ 2. Both the horizon segment and puncture are included.
In each regime separately the spherical diagram occurs under
the same differential and geometric hypotheses. The upper bound
allows product-cone deficits on the tested finite axes. A forbidden
diagram requires an excess on at least one of these axes.

The external question is the one in §S7.1 of arXiv:2612.22142v1 and
§1 of arXiv:2012.00381v2. The Weyl equations and charts follow
arXiv:2008.12761v2, with the extremal end of arXiv:0906.5565v4.
This statement starts with the full five-dimensional coordinate
Ricci tensor in a Weyl chart. No mass coefficient, reduced field
equation, reconstruction theorem or prescribed pole conditions are
among its hypotheses. -/
def Claim.vacuumLens : Prop :=
  ∀ punctured : Bool,
    let diagrams := {shape | ∃ w e, VacuumExterior w e ∧
      (e.h = 0 ↔ punctured = true) ∧ e.diagram = shape}
    ([(0,1)], [(1,0)], 1) ∈ diagrams ∧
      diagrams ⊆ {([(0,1)], [(1,0)], 1), ([(0,1),(1,0)], [(1,0)], 0)}

end

end TruthMines.Results.WeylBlackLens
