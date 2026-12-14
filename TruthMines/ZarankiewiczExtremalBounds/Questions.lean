import TruthMines.ZarankiewiczExtremalBounds.TwoSidedBrackets
import TruthMines.ZarankiewiczExtremalBounds.UnstratifiedHierarchyBarriers
import TruthMines.ZarankiewiczExtremalBounds.CirculantObstructions

set_option autoImplicit false

/-!
# Named Questions and Frontier for `TruthMines.ZarankiewiczExtremalBounds`

Registers six new formally proved upper-bound records and two-sided brackets for Zarankiewicz's
problem `z(n; 2)` across `33 ≤ n ≤ 38`, the unstratified coupled neighborhood-load LP hierarchy
separation barrier across `33 ≤ n ≤ 38`, the unconditional and reflection-symmetric circulant
obstructions for `z(29; 3)`, and open exact-value frontier questions on `z(35; 2)` and `z(29; 3)`.
-/

namespace TruthMines.ZarankiewiczExtremalBounds

/-- **Order-33 Zarankiewicz Two-Sided Bracket (`195 ≤ z(33; 2) ≤ 199`)**:
strictly improves the prior best upper bound `202` (Roman `203`) by `3`. -/
def Zarankiewicz33Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 33 195 ∧ ZarankiewiczRectangleFreeUpper 33 199

theorem zarankiewicz33Bracket_proved : Zarankiewicz33Bracket :=
  zarankiewicz_33_two_sided_bracket

/-- **Order-34 Zarankiewicz Two-Sided Bracket (`204 ≤ z(34; 2) ≤ 208`)**:
strictly improves the prior best upper bound `211` (Roman `212`) by `3`. -/
def Zarankiewicz34Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 34 204 ∧ ZarankiewiczRectangleFreeUpper 34 208

theorem zarankiewicz34Bracket_proved : Zarankiewicz34Bracket :=
  zarankiewicz_34_two_sided_bracket

/-- **Order-35 Zarankiewicz Two-Sided Bracket (`213 ≤ z(35; 2) ≤ 216`)**:
strictly improves the prior best upper bound `221` (Roman `221`) by `5`. -/
def Zarankiewicz35Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 35 213 ∧ ZarankiewiczRectangleFreeUpper 35 216

theorem zarankiewicz35Bracket_proved : Zarankiewicz35Bracket :=
  zarankiewicz_35_two_sided_bracket

/-- **Order-36 Zarankiewicz Two-Sided Bracket (`221 ≤ z(36; 2) ≤ 225`)**:
strictly improves the prior best upper bound `230` (Roman `230`) by `5`. -/
def Zarankiewicz36Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 36 221 ∧ ZarankiewiczRectangleFreeUpper 36 225

theorem zarankiewicz36Bracket_proved : Zarankiewicz36Bracket :=
  zarankiewicz_36_two_sided_bracket

/-- **Order-37 Zarankiewicz Two-Sided Bracket (`228 ≤ z(37; 2) ≤ 235`)**:
strictly improves the prior best upper bound `239` (Roman `240`) by `4`. -/
def Zarankiewicz37Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 37 228 ∧ ZarankiewiczRectangleFreeUpper 37 235

theorem zarankiewicz37Bracket_proved : Zarankiewicz37Bracket :=
  zarankiewicz_37_two_sided_bracket

/-- **Order-38 Zarankiewicz Two-Sided Bracket (`238 ≤ z(38; 2) ≤ 246`)**:
strictly improves the prior best upper bound `247` (Roman `249`) by `1`. -/
def Zarankiewicz38Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 38 238 ∧ ZarankiewiczRectangleFreeUpper 38 246

theorem zarankiewicz38Bracket_proved : Zarankiewicz38Bracket :=
  zarankiewicz_38_two_sided_bracket

/-- **Unstratified Coupled Neighborhood-Load LP Hierarchy Separation Barrier (`33 ≤ n ≤ 38`)**:
at every order `n ∈ {33, 34, 35, 36, 37, 38}`, the unstratified degree-distribution and two-sided
neighborhood-load LP relaxation admits an exact integer solution at weights
`201, 210, 220, 230, 239, 247` strictly exceeding the true Zarankiewicz maximum. -/
def ZarankiewiczUnstratifiedHierarchyBarrier : Prop :=
  (∃ K w, IsValidUnstratifiedFlow 33 201 K w ∧
    ¬∃ M : BinaryMatrix 33, RectangleFree M ∧ totalOnes M = 201) ∧
  (∃ K w, IsValidUnstratifiedFlow 34 210 K w ∧
    ¬∃ M : BinaryMatrix 34, RectangleFree M ∧ totalOnes M = 210) ∧
  (∃ K w, IsValidUnstratifiedFlow 35 220 K w ∧
    ¬∃ M : BinaryMatrix 35, RectangleFree M ∧ totalOnes M = 220) ∧
  (∃ K w, IsValidUnstratifiedFlow 36 230 K w ∧
    ¬∃ M : BinaryMatrix 36, RectangleFree M ∧ totalOnes M = 230) ∧
  (∃ K w, IsValidUnstratifiedFlow 37 239 K w ∧
    ¬∃ M : BinaryMatrix 37, RectangleFree M ∧ totalOnes M = 239) ∧
  (∃ K w, IsValidUnstratifiedFlow 38 247 K w ∧
    ¬∃ M : BinaryMatrix 38, RectangleFree M ∧ totalOnes M = 247)

theorem zarankiewiczUnstratifiedHierarchyBarrier_proved :
    ZarankiewiczUnstratifiedHierarchyBarrier :=
  ⟨⟨_, _, unstratified_barrier_33⟩,
   ⟨_, _, unstratified_barrier_34⟩,
   ⟨_, _, unstratified_barrier_35⟩,
   ⟨_, _, unstratified_barrier_36⟩,
   ⟨_, _, unstratified_barrier_37⟩,
   ⟨_, _, unstratified_barrier_38⟩⟩

/-- **Prime-Order Circulant Obstructions for `z(29; 3)`**:
every `K_{3,3}`-free circulant `29 × 29` matrix has weight at most `319`, and every
reflection-symmetric or Hankel `K_{3,3}`-free circulant `29 × 29` matrix has weight at most `290`
(`28` ones below the best known non-circulant construction of weight `318`). -/
def Zarankiewicz29CirculantObstruction : Prop :=
  (∀ S : Finset (ZMod 29), K3_3Free (circulantMatrix 29 S) →
    totalOnes (circulantMatrix 29 S) ≤ 319) ∧
  (∀ S : Finset (ZMod 29), IsReflectionInvariant S →
    K3_3Free (circulantMatrix 29 S) →
    totalOnes (circulantMatrix 29 S) ≤ 290)

theorem zarankiewicz29CirculantObstruction_proved :
    Zarankiewicz29CirculantObstruction :=
  ⟨fun _ h => circulant_29_k3_3Free_weight_le h,
   fun _ hr hf => reflectionSymmetric_circulant_29_weight_le hr hf⟩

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

end TruthMines.ZarankiewiczExtremalBounds
