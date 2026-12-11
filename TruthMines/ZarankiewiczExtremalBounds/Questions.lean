import TruthMines.Frontier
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

/-- **Order-Thirty-Three Zarankiewicz Two-Sided Bracket (`195 ≤ z(33; 2) ≤ 199`)**:
strictly improves the prior best upper bound `202` (Roman `203`) by `3`. -/
@[open_question, search_keys "Zarankiewicz problem" "z(33; 2)" "rectangle-free matrix" "OEIS A072567" "199" "202"]
def ZarankiewiczThirtyThreeBracket : Prop :=
  ZarankiewiczRectangleFreeLower 33 195 ∧ ZarankiewiczRectangleFreeUpper 33 199

theorem zarankiewiczThirtyThreeBracket_proved : ZarankiewiczThirtyThreeBracket :=
  zarankiewicz_thirtyThree_two_sided_bracket

/-- **Order-Thirty-Four Zarankiewicz Two-Sided Bracket (`204 ≤ z(34; 2) ≤ 208`)**:
strictly improves the prior best upper bound `211` (Roman `212`) by `3`. -/
@[open_question, search_keys "Zarankiewicz problem" "z(34; 2)" "rectangle-free matrix" "OEIS A072567" "208" "211"]
def ZarankiewiczThirtyFourBracket : Prop :=
  ZarankiewiczRectangleFreeLower 34 204 ∧ ZarankiewiczRectangleFreeUpper 34 208

theorem zarankiewiczThirtyFourBracket_proved : ZarankiewiczThirtyFourBracket :=
  zarankiewicz_thirtyFour_two_sided_bracket

/-- **Order-Thirty-Five Zarankiewicz Two-Sided Bracket (`213 ≤ z(35; 2) ≤ 216`)**:
strictly improves the prior best upper bound `221` (Roman `221`) by `5`. -/
@[open_question, search_keys "Zarankiewicz problem" "z(35; 2)" "rectangle-free matrix" "OEIS A072567" "216" "221"]
def ZarankiewiczThirtyFiveBracket : Prop :=
  ZarankiewiczRectangleFreeLower 35 213 ∧ ZarankiewiczRectangleFreeUpper 35 216

theorem zarankiewiczThirtyFiveBracket_proved : ZarankiewiczThirtyFiveBracket :=
  zarankiewicz_thirtyFive_two_sided_bracket

/-- **Order-Thirty-Six Zarankiewicz Two-Sided Bracket (`221 ≤ z(36; 2) ≤ 225`)**:
strictly improves the prior best upper bound `230` (Roman `230`) by `5`. -/
@[open_question, search_keys "Zarankiewicz problem" "z(36; 2)" "rectangle-free matrix" "OEIS A072567" "225" "230"]
def ZarankiewiczThirtySixBracket : Prop :=
  ZarankiewiczRectangleFreeLower 36 221 ∧ ZarankiewiczRectangleFreeUpper 36 225

theorem zarankiewiczThirtySixBracket_proved : ZarankiewiczThirtySixBracket :=
  zarankiewicz_thirtySix_two_sided_bracket

/-- **Order-Thirty-Seven Zarankiewicz Two-Sided Bracket (`228 ≤ z(37; 2) ≤ 235`)**:
strictly improves the prior best upper bound `239` (Roman `240`) by `4`. -/
@[open_question, search_keys "Zarankiewicz problem" "z(37; 2)" "rectangle-free matrix" "OEIS A072567" "235" "239"]
def ZarankiewiczThirtySevenBracket : Prop :=
  ZarankiewiczRectangleFreeLower 37 228 ∧ ZarankiewiczRectangleFreeUpper 37 235

theorem zarankiewiczThirtySevenBracket_proved : ZarankiewiczThirtySevenBracket :=
  zarankiewicz_thirtySeven_two_sided_bracket

/-- **Order-Thirty-Eight Zarankiewicz Two-Sided Bracket (`238 ≤ z(38; 2) ≤ 246`)**:
strictly improves the prior best upper bound `247` (Roman `249`) by `1`. -/
@[open_question, search_keys "Zarankiewicz problem" "z(38; 2)" "rectangle-free matrix" "OEIS A072567" "246" "247"]
def ZarankiewiczThirtyEightBracket : Prop :=
  ZarankiewiczRectangleFreeLower 38 238 ∧ ZarankiewiczRectangleFreeUpper 38 246

theorem zarankiewiczThirtyEightBracket_proved : ZarankiewiczThirtyEightBracket :=
  zarankiewicz_thirtyEight_two_sided_bracket

/-- **Unstratified Coupled Neighborhood-Load LP Hierarchy Separation Barrier (`33 ≤ n ≤ 38`)**:
at every order `n ∈ {33, 34, 35, 36, 37, 38}`, the unstratified degree-distribution and two-sided
neighborhood-load LP relaxation admits an exact integer solution at weights
`201, 210, 220, 230, 239, 247` strictly exceeding the true Zarankiewicz maximum. -/
@[open_question, search_keys "Zarankiewicz problem" "linear programming barrier" "Roman bound" "Farkas certificate" "degree distribution"]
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
  ⟨⟨_, _, unstratified_barrier_thirtyThree⟩,
   ⟨_, _, unstratified_barrier_thirtyFour⟩,
   ⟨_, _, unstratified_barrier_thirtyFive⟩,
   ⟨_, _, unstratified_barrier_thirtySix⟩,
   ⟨_, _, unstratified_barrier_thirtySeven⟩,
   ⟨_, _, unstratified_barrier_thirtyEight⟩⟩

/-- **Prime-Order Circulant Obstructions for `z(29; 3)`**:
every `K_{3,3}`-free circulant `29 × 29` matrix has weight at most `319`, and every
reflection-symmetric or Hankel `K_{3,3}`-free circulant `29 × 29` matrix has weight at most `290`
(`28` ones below the best known non-circulant construction of weight `318`). -/
@[open_question, search_keys "Zarankiewicz problem" "z(29; 3)" "circulant matrix" "K3,3-free" "318" "290"]
def ZarankiewiczTwentyNineCirculantObstruction : Prop :=
  (∀ S : Finset (ZMod 29), ThreeByThreeFree (circulantMatrix 29 S) →
    totalOnes (circulantMatrix 29 S) ≤ 319) ∧
  (∀ S : Finset (ZMod 29), IsReflectionInvariant S →
    ThreeByThreeFree (circulantMatrix 29 S) →
    totalOnes (circulantMatrix 29 S) ≤ 290)

theorem zarankiewiczTwentyNineCirculantObstruction_proved :
    ZarankiewiczTwentyNineCirculantObstruction :=
  ⟨fun _ h => circulant_twentyNine_threeByThreeFree_weight_le h,
   fun _ hr hf => reflectionSymmetric_circulant_twentyNine_weight_le hr hf⟩

/-- **Open Exact-Value Problem for `z(35; 2)` (`z(35; 2) ≤ 213`)**:
determine whether every `35 × 35` rectangle-free binary matrix has at most `213` ones
(matching the certified lower-bound witness inside `213 ≤ z(35; 2) ≤ 216`). -/
@[open_question, search_keys "Zarankiewicz problem" "z(35; 2)" "213" "216" "OEIS A072567"]
def ZarankiewiczThirtyFiveExactValue : Prop :=
  ZarankiewiczRectangleFreeUpper 35 213

/-- **Open Upper-Bound Problem for `z(29; 3)` (`z(29; 3) ≤ 318`)**:
determine whether every `29 × 29` `K_{3,3}`-free binary matrix has at most `318` ones
(matching the best known non-circulant construction). -/
@[open_question, search_keys "Zarankiewicz problem" "z(29; 3)" "318" "K3,3-free" "bipartite Turan"]
def ZarankiewiczTwentyNineThreeByThreeExact : Prop :=
  ∀ M : BinaryMatrix 29, ThreeByThreeFree M → totalOnes M ≤ 318

end TruthMines.ZarankiewiczExtremalBounds
