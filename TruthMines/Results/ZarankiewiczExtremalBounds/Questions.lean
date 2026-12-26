module

public import TruthMines.Results.ZarankiewiczExtremalBounds.Statement

/-!
# Open Frontier Questions for Zarankiewicz's Problem (`z(35; 2)` and `z(29; 3)`)

Settled two-sided brackets for `33 ≤ n ≤ 38`, the unstratified hierarchy separation barriers,
and prime-order circulant obstructions for `z(29; 3)` live in `Statement.lean` and `Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ZarankiewiczExtremalBounds

/-- **Open Exact-Value Problem for `z(35; 2)` (`z(35; 2) ≤ 213`)**:
determine whether every `35 × 35` rectangle-free binary matrix has at most `213` ones
(matching the certified lower-bound witness inside `213 ≤ z(35; 2) ≤ 216`). -/
def Zarankiewicz35ExactValue : Prop :=
  ZarankiewiczRectangleFreeUpper 35 213

/-- **Open Upper-Bound Problem for `z(29; 3)` (`z(29; 3) ≤ 318`)**:
determine whether every `29 × 29` `K_{3,3}`-free binary matrix has at most `318` ones
(matching the best known non-circulant construction). -/
def Zarankiewicz29K3_3Exact : Prop :=
  ∀ M : BinaryMatrix 29, K3_3Free M → totalOnes M ≤ 318

end TruthMines.Results.ZarankiewiczExtremalBounds
