import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.Algebraic.Defs
import TruthMines.Frontier
import TruthMines.TransferKrullPositiveSemirings.MainTheorems

/-!
# Named Questions and Frontier for Transfer Krull Positive Semirings

This module registers the settled questions and open follow-up questions surrounding Question 6.6
(`ques:mixed`) and Section 6.1 of Bilakanti, Gotti, Kandasamy, and Polo,
*On the bi-Krull property in positive semirings* (`arXiv:2611.38692v1`).

## Settled
* `MixedAdditiveKrullMultiplicativeTransferKrull` (**disproved**): Question 6.6 (`ques:mixed`)
  asking whether every positive semiring with Krull additive monoid and transfer Krull
  multiplicative monoid must equal `ℕ`.
* `AddFreeMulHalfFactorialPositiveSemiringExists` (**proved**): there exists a positive semiring
  `S ≠ ℕ` whose additive monoid is free commutative and whose nonzero multiplicative monoid is
  reduced and half-factorial.

## Open follow-up questions
* `AlgebraicMixedAdditiveKrullMultiplicativeTransferKrull`: does Question 6.6 hold when every
  element of `S` is algebraic over `ℚ`?
* `AlgebraicAdditiveTransferKrullMultiplicativeKrull`: Section 6.1 question asking
  whether every algebraic element of a positive semiring with transfer Krull additive monoid and
  Krull multiplicative monoid must lie in `ℕ`.
-/

set_option autoImplicit false

namespace TruthMines.TransferKrullPositiveSemirings

open _root_.TransferKrullPositiveSemirings

/-! ## Settled questions -/

/-- Question 6.6 (`ques:mixed`) of Bilakanti, Gotti, Kandasamy, and Polo (`arXiv:2611.38692v1`):
must every positive semiring `S` with Krull additive monoid `(S, +)` and transfer Krull
multiplicative monoid `S^•` equal `ℕ`? (**Disproved**.) -/
@[open_question, search_keys "2611.38692" "bi-Krull" "transfer Krull positive semiring"]
def MixedAdditiveKrullMultiplicativeTransferKrull : Prop :=
  ∀ S : Subsemiring ℝ,
    IsPositiveSemiring S →
    IsKrullMonoid (Multiplicative S) →
    IsTransferKrull (NonzeroMonoid S) →
    (S : Set ℝ) = Set.range ((↑) : ℕ → ℝ)

/-- Refutation of `MixedAdditiveKrullMultiplicativeTransferKrull`. -/
theorem mixedAdditiveKrullMultiplicativeTransferKrull_disproved :
    ¬ MixedAdditiveKrullMultiplicativeTransferKrull :=
  mixed_addKrull_mulTransferKrull_eq_nat_false

/-- Existence of a positive semiring `S ≠ ℕ` whose additive monoid is free commutative and whose
nonzero multiplicative monoid is reduced and half-factorial. (**Proved**.) -/
@[open_question, search_keys "2611.38692" "bi-Krull" "transfer Krull positive semiring"]
def AddFreeMulHalfFactorialPositiveSemiringExists : Prop :=
  ∃ S : Subsemiring ℝ,
    IsPositiveSemiring S ∧
    (S : Set ℝ) ≠ Set.range ((↑) : ℕ → ℝ) ∧
    (∃ P : Type, Nonempty (Multiplicative S ≃* Multiplicative (P →₀ ℕ))) ∧
    HasDivisorTheory (Multiplicative S) ∧
    IsReducedMonoid (NonzeroMonoid S) ∧
    IsHalfFactorial (NonzeroMonoid S)

/-- Proof of `AddFreeMulHalfFactorialPositiveSemiringExists`. -/
theorem addFreeMulHalfFactorialPositiveSemiringExists_proved :
    AddFreeMulHalfFactorialPositiveSemiringExists :=
  exists_addFree_mulHalfFactorial_positiveSemiring_ne_nat

/-! ## Open follow-up questions -/

/-- Algebraic restriction of Question 6.6 (`ques:mixed`): if `S` is a positive semiring of real
algebraic numbers with Krull additive monoid `(S, +)` and transfer Krull multiplicative monoid
`S^•`, must `S = ℕ`? -/
@[open_question, search_keys "2611.38692" "bi-Krull" "transfer Krull positive semiring"]
def AlgebraicMixedAdditiveKrullMultiplicativeTransferKrull : Prop :=
  ∀ S : Subsemiring ℝ,
    IsPositiveSemiring S →
    (∀ x ∈ S, IsAlgebraic ℚ x) →
    IsKrullMonoid (Multiplicative S) →
    IsTransferKrull (NonzeroMonoid S) →
    (S : Set ℝ) = Set.range ((↑) : ℕ → ℝ)

/-- Open question from Section 6.1 of Bilakanti, Gotti, Kandasamy, and Polo
(`arXiv:2611.38692v1`): if `S` is a positive semiring whose additive monoid `(S, +)` is transfer
Krull and whose multiplicative monoid `S^•` is Krull, must every algebraic element of `S` belong
to `ℕ`? -/
@[open_question, search_keys "2611.38692" "bi-Krull" "transfer Krull positive semiring"]
def AlgebraicAdditiveTransferKrullMultiplicativeKrull : Prop :=
  ∀ S : Subsemiring ℝ,
    IsPositiveSemiring S →
    IsTransferKrull (Multiplicative S) →
    IsKrullMonoid (NonzeroMonoid S) →
    ∀ x ∈ S, IsAlgebraic ℚ x → x ∈ Set.range ((↑) : ℕ → ℝ)

end TruthMines.TransferKrullPositiveSemirings
