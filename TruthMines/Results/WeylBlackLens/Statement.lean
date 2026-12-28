module

public import TruthMines.Results.WeylBlackLens.Statement.Exterior

/-!
# Rod rigidity from the classical five-dimensional vacuum Weyl equations
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

/-- Every one-horizon Weyl-chart boundary problem satisfying
VacuumExterior with finitely many axes has one of the two indicated
full rod diagrams. Its horizon determinant is 1 or 0. The
spacetime-to-chart reduction and horizon topology identification
are not formalized here; with those geometric inputs the bound
excludes L(p,q) for p ≥ 2. Both the segment and puncture are included.
In each regime separately the spherical diagram occurs under
the same differential and geometric hypotheses. The upper bound
allows the selected Gram-slope opening fractions in (0,1] (one means
smooth): the first two finite axes from the left and first from the right.
For their interpretation as absolute physical cone openings, use a
product-cone corner model and the asymptotically normalized proper
radial metric. With that interpretation, a forbidden diagram needs
an excess on at least one of the tested axes.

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
