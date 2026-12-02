import TruthMines.Frontier
import TruthMines.MetacyclicGroupDeterminants.MainTheorems

/-!
# Named Questions and Frontier for Integer Group Determinants of `C_{p^2} ⋊ C_p`

This module registers our uniform-`p` resolution of the Section 8 open question of
Chatchawan Panraksa, *Integer group determinants for the metacyclic group `C_{p^2} ⋊ C_p`*
(`arXiv:2611.38870`), together with the divisibility lower bound of Theorem A(c) and the
non-sufficiency sub-question motivated by Section 8 Problem `prob:suff` for `p ≥ 7`.

## Settled
* `MetacyclicGroupDeterminantMinimalPrimePowerExcluded` (**proved**): for every prime `p ≥ 5`,
  neither `p^(2*p + 3)` nor `-p^(2*p + 3)` is an integer group determinant of `C_{p^2} ⋊ C_p`.
* `MetacyclicGroupDeterminantDivisibilityThreshold` (**proved**): for every odd prime `p`,
  every integer group determinant of `C_{p^2} ⋊ C_p` divisible by `p` is divisible by
  `p^(2*p + 3)` (divisibility lower bound of Panraksa Theorem A(c)).

## Open next questions
* `MetacyclicGroupDeterminantCoprimeSufficientCriterion`: non-sufficiency sub-question motivated
  by Panraksa Section 8 Problem `prob:suff` (which asks to determine `S^*(G_p)` and what
  conditions must be added to Proposition `prop:nec` to obtain a sufficient criterion), asking
  whether Proposition `prop:nec` fails to be sufficient for `S^*(G_p)` at every prime `p ≥ 7`.
-/

set_option autoImplicit false

namespace TruthMines.MetacyclicGroupDeterminants

open _root_.MetacyclicGroupDeterminants

/-! ## Settled questions -/

/-- Uniform-`p` resolution of the Section 8 open question of Panraksa (`arXiv:2611.38870`):
for every prime `p ≥ 5`, neither `(p : ℤ)^(2*p + 3)` nor `-((p : ℤ)^(2*p + 3))` is an integer
group determinant of `G_p = C_{p^2} ⋊ C_p`. -/
@[open_question, search_keys "2611.38870" "Panraksa" "group determinant" "metacyclic"]
def MetacyclicGroupDeterminantMinimalPrimePowerExcluded : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ¬ IsGroupDeterminant p ((p : ℤ) ^ (2 * p + 3)) ∧
    ¬ IsGroupDeterminant p (-((p : ℤ) ^ (2 * p + 3)))

/-- Proof of `MetacyclicGroupDeterminantMinimalPrimePowerExcluded`. -/
theorem metacyclicGroupDeterminantMinimalPrimePowerExcluded_proved :
    MetacyclicGroupDeterminantMinimalPrimePowerExcluded :=
  fun _ _ hpGe =>
    ⟨not_isGroupDeterminant_pow_two_mul_add_three hpGe,
     not_isGroupDeterminant_neg_pow_two_mul_add_three hpGe⟩

/-- Divisibility threshold theorem (Panraksa `arXiv:2611.38870`, Theorem A(c)):
for every odd prime `p`, every integer group determinant of `G_p = C_{p^2} ⋊ C_p` divisible by
`p` is divisible by `p^(2*p + 3)`. -/
@[open_question, search_keys "2611.38870" "Panraksa" "group determinant" "metacyclic"]
def MetacyclicGroupDeterminantDivisibilityThreshold : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ F : MetacyclicGroup p → ℤ,
      (p : ℤ) ∣ groupDet F → (p : ℤ) ^ (2 * p + 3) ∣ groupDet F

/-- Proof of `MetacyclicGroupDeterminantDivisibilityThreshold`. -/
theorem metacyclicGroupDeterminantDivisibilityThreshold_proved :
    MetacyclicGroupDeterminantDivisibilityThreshold :=
  fun _ _ hodd F hdvd => dvd_pow_two_mul_add_three_of_dvd_groupDet hodd F hdvd

/-! ## Open next question -/

/-- Non-sufficiency sub-question motivated by Panraksa `arXiv:2611.38870`, Section 8 Problem
`prob:suff` (which asks to determine `S^*(G_p)` and what conditions must be added to Proposition
`prop:nec` for sufficiency): does the norm-divisor necessary condition of Proposition `prop:nec`
fail to be sufficient for `S^*(G_p)` at every prime `p ≥ 7`, as it does at `p = 5` (witnessed by
`418`)? -/
@[open_question, search_keys "2611.38870" "Panraksa" "group determinant" "metacyclic"]
def MetacyclicGroupDeterminantCoprimeSufficientCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p →
    ∃ m : ℤ, ¬ ((p : ℤ) ∣ m) ∧
      ((p : ℤ) ^ 2 ∣ m ^ (p - 1) - 1) ∧
      (∃ β : CycInt p, 0 < Algebra.norm ℤ β ∧ Algebra.norm ℤ β ∣ m ∧
        (p : ℤ) ^ 3 ∣ (m * Algebra.norm ℤ β ^ p) ^ (p - 1) - 1) ∧
      ¬ IsGroupDeterminant p m

end TruthMines.MetacyclicGroupDeterminants
