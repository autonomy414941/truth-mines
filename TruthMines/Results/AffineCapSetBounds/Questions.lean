module

public import TruthMines.Results.AffineCapSetBounds.Statement

/-!
# Open Frontier Questions for Affine Ternary Cap Sets in `AG(d, 3)`

Settled cap-set lower bounds for `13 ≤ d ≤ 22` and the affine-centroid reflection-lift obstruction
live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.AffineCapSetBounds

/-- **Open 7-Dimensional Cap-Set Threshold (`r_3(𝔽_3^7) ≥ 237`)**:
Does there exist a cap set of cardinality `237` in `AG(7, 3)` (currently `236 ≤ r_3(𝔽_3^7) ≤ 286`)? -/
def CapSet7OpenThreshold : Prop :=
  ∃ S : Finset (TernarySpace 7), IsCapSet S ∧ 237 ≤ S.card

/-- **Open 10-Dimensional Cap-Set Threshold (`r_3(𝔽_3^10) ≥ 2,433`)**:
Does there exist a cap set of cardinality `2,433` in `AG(10, 3)` (surpassing Edel's `2,432`-cap)? -/
def CapSet10OpenThreshold : Prop :=
  ∃ S : Finset (TernarySpace 10), IsCapSet S ∧ 2433 ≤ S.card

end TruthMines.Results.AffineCapSetBounds
