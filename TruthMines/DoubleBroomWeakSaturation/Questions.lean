import TruthMines.Frontier
import TruthMines.DoubleBroomWeakSaturation.Main

/-!
# Named Questions and Frontier for Minimum Weakly Saturated Double Brooms

This module registers the settled refutation of Conjecture 10 (`\label{con:double-broom}`) of
Roman Vasquez, *Minimum Weakly Saturated Graphs and Bootstrap Percolation in General Host Graphs*
(`arXiv:2609.01851`), together with the complete classification of all minimum weakly saturated
double brooms `B(leftLeaves, rightLeaves, spineLen)` for `leftLeaves, rightLeaves, spineLen ≥ 1`.

## Settled
* `VasquezDoubleBroomConjecture` (**refuted**, `holds = false`): Vasquez's Conjecture 10 asserting
  that every minimum weakly saturated double broom has odd backbone length is false, witnessed by
  the infinite family of totally minimum weakly saturated single-leaf even-backbone brooms
  `B(1, rightLeaves, 2 * halfSpine)` (`rightLeaves ≥ 1`, `halfSpine ≥ 1`), including the `6`-vertex
  non-path broom `B(1, 2, 2)`.
* `DoubleBroomMinimumWeakSaturationClassification` (**proved**, `holds = true`): complete
  if-and-only-if classification of all minimum weakly saturated double brooms
  `B(leftLeaves, rightLeaves, spineLen)` with `leftLeaves, rightLeaves, spineLen ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.DoubleBroomWeakSaturation

/-! ## Settled questions -/

/-- Conjecture 10 (`\label{con:double-broom}`) of Roman Vasquez (`arXiv:2609.01851`): every minimum
weakly saturated double broom `B(leftLeaves, rightLeaves, spineLen)` with
`leftLeaves, rightLeaves, spineLen ≥ 1` is isomorphic to an odd-backbone double broom
`B(leftOther, rightOther, 2 * halfOther + 1)` with `leftOther, rightOther ≥ 1`. -/
@[open_question, search_keys "2609.01851" "Vasquez" "double broom" "minimum weakly saturated" "bootstrap percolation"]
def VasquezDoubleBroomConjecture : Prop :=
  vasquezDoubleBroomConjecture

/-- Refutation of `VasquezDoubleBroomConjecture`. -/
theorem vasquezDoubleBroomConjecture_disproved : ¬ VasquezDoubleBroomConjecture :=
  not_vasquez_doubleBroom_conjecture

/-- Complete classification of minimum weakly saturated double brooms
`B(leftLeaves, rightLeaves, spineLen)` for `leftLeaves, rightLeaves, spineLen ≥ 1`, together with
total minimum weak saturation of the even-backbone single-leaf family. -/
@[open_question, search_keys "2609.01851" "Vasquez" "double broom" "minimum weakly saturated" "bootstrap percolation"]
def DoubleBroomMinimumWeakSaturationClassification : Prop :=
  (∀ leftLeaves rightLeaves spineLen : ℕ,
    1 ≤ leftLeaves → 1 ≤ rightLeaves → 1 ≤ spineLen →
    (IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves spineLen) ↔
      (spineLen = 1 ∧ (leftLeaves ≤ 2 ∨ rightLeaves ≤ 2)) ∨
      (Even spineLen ∧ (leftLeaves = 1 ∨ rightLeaves = 1)) ∨
      (Odd spineLen ∧ 3 ≤ spineLen))) ∧
  (∀ rightLeaves halfSpine : ℕ,
    1 ≤ rightLeaves → 1 ≤ halfSpine →
    IsTotallyMinimumWeaklySaturated (doubleBroom 1 rightLeaves (2 * halfSpine)))

/-- Proof of `DoubleBroomMinimumWeakSaturationClassification`. -/
theorem doubleBroomMinimumWeakSaturationClassification_proved :
    DoubleBroomMinimumWeakSaturationClassification :=
  ⟨fun _ _ _ hleft hright hspine => doubleBroom_isMinimumWeaklySaturated_iff hleft hright hspine,
   fun _ _ hright hhalf => doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated hright hhalf⟩

end TruthMines.DoubleBroomWeakSaturation
