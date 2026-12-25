import TruthMines.TwinPrimeActiveTubeBounds.EnlargedSimplexRecordsAndCeiling
import TruthMines.TwinPrimeActiveTubeBounds.StandardSimplexUpperBound

/-!
# Registered Frontier Questions and Settled Theorems: Twin Prime Active-Tube and Simplex Bounds

This module registers five settled variational theorems
together with three open frontier conjectures (`TwinPrimeConjecture`,
`PolignacEvenShiftConjecture`, `PolymathStandard53Exceeds4`) using
`@[open_question, search_keys ...]`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.TwinPrimeActiveTubeBounds

/-! ## Settled questions -/

/-- **Universal `k = 3` Enlarged-Simplex Parity Ceiling Across All `0 ≤ ε < 1`**:
`M_{3, ε} ≤ 2 - (1 - ε) / 10 < 2` for every `ε ∈ [0, 1)`, sharpening Polymath8b Proposition 6.5's
`(3 / 2) log 5 ≈ 2.41416` and blocking the Polymath8b Theorem 3.12 enlarged-simplex criterion
`M_{3, ε} > 2 / θ` (`m = 1`, with its `EH`/`GEH` restrictions) for every `ε ∈ [0, 1)` even at
`θ = 1` (note that Polymath8b Theorem 3.2(xii) instead obtains `DHL[3, 2]` under `GEH` via
Theorems 3.14–3.15). -/
def EnlargedMaynardThreeUniversalCeiling : Prop :=
  ∀ eps : ℝ, 0 ≤ eps → eps < 1 →
    enlargedMaynardConstant 2 eps ≤ 2 - (1 - eps) / 10 ∧
      enlargedMaynardConstant 2 eps < 2

theorem enlargedMaynardThreeUniversalCeiling_proved :
    EnlargedMaynardThreeUniversalCeiling := fun _ hlo hhi =>
  ⟨enlargedMaynardConstant_two_le_universal hlo hhi,
    enlargedMaynardConstant_two_lt_two hlo hhi⟩

/-- **Improved Active-Tube Lower Bound on `M_{3, ε}` (`1.944528… > 1.91726`)**:
`M_{3, ε} ≥ 2 - (48253040149 / 438791723898) (1 - ε)` for all `1 / 3 ≤ ε < 1`, and at Polymath8b
Remark 7.4's benchmark `ε = 56 / 113`, `M_{3, 56/113} ≥ 21973171 / 11300000 > 95863 / 50000 = 1.91726`. -/
def EnlargedMaynardThreeRecordLowerBound : Prop :=
  (∀ eps : ℝ, (1 : ℝ) / 3 ≤ eps → eps < 1 →
    2 - ((48253040149 : ℝ) / 438791723898) * (1 - eps) ≤ enlargedMaynardConstant 2 eps) ∧
    ((21973171 : ℝ) / 11300000) ≤ enlargedMaynardConstant 2 ((56 : ℝ) / 113) ∧
    ((95863 : ℝ) / 50000) < (21973171 : ℝ) / 11300000

theorem enlargedMaynardThreeRecordLowerBound_proved :
    EnlargedMaynardThreeRecordLowerBound :=
  ⟨fun _ hlo hhi => (enlargedMaynardConstant_two_ge_activeTube hlo hhi).2,
    enlargedMaynardConstant_two_record.1,
    enlargedMaynardConstant_two_record.2⟩

/-- **Exact `k = 3 → 4` Parity-Threshold Sign Flip and Improved Lower Bound on `M_{4, ε}`
(`2.0722 > 2.05411`)**:
`M_{3, ε} < 2 < 2 + (16278278572637 / 150264146243312) (1 - ε) ≤ M_{4, ε}` across `1 / 3 ≤ ε < 1`,
and `M_{4, 1/3} ≥ 10361 / 5000 = 2.0722 > 205411 / 100000 = 2.05411` (improving Polymath8b
Remark 7.4). -/
def EnlargedMaynardFourParityCrossingAndRecord : Prop :=
  (∀ eps : ℝ, (1 : ℝ) / 3 ≤ eps → eps < 1 →
    2 + ((16278278572637 : ℝ) / 150264146243312) * (1 - eps) ≤ enlargedMaynardConstant 3 eps ∧
      enlargedMaynardConstant 2 eps < 2 ∧
      2 < enlargedMaynardConstant 3 eps) ∧
    ((10361 : ℝ) / 5000) ≤ enlargedMaynardConstant 3 ((1 : ℝ) / 3) ∧
    ((205411 : ℝ) / 100000) < (10361 : ℝ) / 5000

theorem enlargedMaynardFourParityCrossingAndRecord_proved :
    EnlargedMaynardFourParityCrossingAndRecord :=
  ⟨fun _ hlo hhi =>
    ⟨(enlargedMaynardConstant_three_ge_activeTube hlo hhi).2,
      (enlargedMaynardConstant_parity_threshold_crossing hlo hhi).1,
      (enlargedMaynardConstant_parity_threshold_crossing hlo hhi).2⟩,
    enlargedMaynardConstant_three_record.1,
    enlargedMaynardConstant_three_record.2⟩

/-- **Exact `(k - 1)`-Dimensional Active-Tube Variational Reduction**:
For every `m : ℕ` (`k = m + 2 ≥ 2`), every `ε ∈ [1 / 3, 1)`, and every coordinate-symmetric
continuous profile `φ` on `ℝ^{m+1}`, the `(m + 2)`-dimensional enlarged-simplex numerator and
denominator of `activeTubeLift (1 - ε) φ` reduce without remainder to `(m + 1)`-dimensional
integrals of `boundaryDefectOp φ` (`A_{m+2} φ`) on `R_{m+1}`. -/
def ActiveTubeVariationalReduction : Prop :=
  ∀ (m : ℕ) (eps : ℝ), (1 : ℝ) / 3 ≤ eps → eps < 1 →
    ∀ φ : (Fin (m + 1) → ℝ) → ℝ, Continuous φ → IsCoordSymmetric φ →
      totalTruncatedMarginalEnergy eps (activeTubeLift (1 - eps) φ) =
        ((m : ℝ) + 2) * (1 - eps) ^ (m + 1) *
          (∫ u in standardSimplex (m + 1), (2 * φ u - (1 - eps) * boundaryDefectOp φ u) ^ 2) ∧
      simplexEnergy (m + 2) (1 + eps) (activeTubeLift (1 - eps) φ) =
        ((m : ℝ) + 2) * (1 - eps) ^ (m + 1) *
          (∫ u in standardSimplex (m + 1),
            φ u * (2 * φ u - (1 - eps) * boundaryDefectOp φ u))

theorem activeTubeVariationalReduction_proved :
    ActiveTubeVariationalReduction := by
  intro m eps hlo hhi φ hcont hsym
  rcases activeTubeLift_numerator_and_denominator_eq hlo hhi hcont hsym with
    ⟨_, _, hnum, hden⟩
  exact ⟨hnum, hden⟩

/-- **Improved Standard-Simplex Upper Bound `M_3 ≤ 8239 / 5000 < (3 / 2) log 3`**:
Strict sharpening of Polymath8b Corollary 6.4 (`M_3 ≤ (3 / 2) log 3 ≈ 1.64791843`) via non-zero
second-order fiber curvature on `R_3`. -/
def StandardMaynardThreeImprovedUpperBound : Prop :=
  standardMaynardConstant 2 ≤ (8239 : ℝ) / 5000 ∧
    ((8239 : ℝ) / 5000) < ((3 : ℝ) / 2) * Real.log 3

theorem standardMaynardThreeImprovedUpperBound_proved :
    StandardMaynardThreeImprovedUpperBound :=
  standardMaynardConstant_two_lt_polymath_bound

/-! ## Open frontier conjectures -/

/-- **Twin Prime Conjecture**: there exist infinitely many primes `p` such that `p + 2` is prime. -/
def TwinPrimeConjecture : Prop :=
  ∀ bound : ℕ, ∃ p : ℕ, bound ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)

/-- **Polignac's Conjecture**: for every positive integer `halfShift ≥ 1`, there exist infinitely
many primes `p` such that `p + 2 * halfShift` is prime. -/
def PolignacEvenShiftConjecture : Prop :=
  ∀ (halfShift bound : ℕ), 1 ≤ halfShift →
    ∃ p : ℕ, bound ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2 * halfShift)

/-- **Polymath8b Section 8 Problem (1) (`M_{53} > 4`)**:
whether the `53`-dimensional standard Maynard-Tao variational constant
`M_{53} = standardMaynardConstant 52` strictly exceeds `4` (which would reduce the unconditional
non-enlarged Bombieri-Vinogradov prime-gap bound from `H(54) = 270` to `H(53) = 264`). -/
def PolymathStandard53Exceeds4 : Prop :=
  (4 : ℝ) < standardMaynardConstant 52

end TruthMines.TwinPrimeActiveTubeBounds
