module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Statements for Upper Bounds on Erdős's Sum-Free Sequence Reciprocal Sum Constants

Defines the 7 positive sum-free set (`A`-sequence) predicates, reciprocal sum quantities,
and constants (`IsPositiveSumFreeSet`, `IsPositiveSumFreeSetGe2`, `IsPositiveSumFreeFinset`,
`setReciprocalSum`, `finsetReciprocalSum`, `sumFreeReciprocalConstant`,
`sumFreeReciprocalConstantGe2`) extracted verbatim from `SumFreeDefs.lean`, and declares the
3 settled `Claim.*` propositions proved in
`TruthMines.Results.SumFreeSequenceReciprocalSum.Solution`. Open questions are preserved
verbatim in `TruthMines.Results.SumFreeSequenceReciprocalSum.Questions`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-- A subset `A ⊆ ℕ` is a **positive sum-free set** (`A`-sequence) if every element is at least `1`
and no subset `S ⊆ A` of cardinality at least `2` sums to an element of `A`. -/
def IsPositiveSumFreeSet (A : Set ℕ) : Prop :=
  (∀ x ∈ A, 1 ≤ x) ∧
  ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → 2 ≤ S.card → S.sum id ∉ A

/-- A positive sum-free set whose elements are all at least `2` (`a₁ ≥ 2`). -/
def IsPositiveSumFreeSetGe2 (A : Set ℕ) : Prop :=
  IsPositiveSumFreeSet A ∧ ∀ x ∈ A, 2 ≤ x

/-- Finite-set specialization of `IsPositiveSumFreeSet`. -/
def IsPositiveSumFreeFinset (F : Finset ℕ) : Prop :=
  IsPositiveSumFreeSet (F : Set ℕ)

/-- Reciprocal sum `∑'_{x ∈ A} 1 / x` of a subset `A ⊆ ℕ`. -/
noncomputable def setReciprocalSum (A : Set ℕ) : ℝ :=
  ∑' x : A, (1 : ℝ) / (x.1 : ℝ)

/-- Finite reciprocal sum `∑_{x ∈ F} 1 / x` of a `Finset ℕ`. -/
noncomputable def finsetReciprocalSum (F : Finset ℕ) : ℝ :=
  ∑ x ∈ F, (1 : ℝ) / (x : ℝ)

/-- **Erdős's Sum-Free Sequence Reciprocal Sum Constant** `R`: the supremum of `∑'_{x ∈ A} 1 / x`
over all positive sum-free sets `A ⊆ ℕ⁺`. -/
noncomputable def sumFreeReciprocalConstant : ℝ :=
  sSup { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSet A ∧ r = setReciprocalSum A }

/-- **Restricted Sum-Free Sequence Reciprocal Sum Constant** `R_{a₁ ≥ 2}`: the supremum of
`∑'_{x ∈ A} 1 / x` over all positive sum-free sets `A ⊆ ℕ` with `∀ x ∈ A, 2 ≤ x`. -/
noncomputable def sumFreeReciprocalConstantGe2 : ℝ :=
  sSup { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSetGe2 A ∧ r = setReciprocalSum A }

end TruthMines.SumFreeSequenceReciprocalSum

namespace TruthMines.Results.SumFreeSequenceReciprocalSum

open TruthMines.SumFreeSequenceReciprocalSum

/-- **Upper Bound `R ≤ 67 / 25 = 2.68` on Erdős's Sum-Free Sequence Reciprocal Sum Constant**:
The supremum of `∑'_{a ∈ A} 1 / a` over all positive sum-free sets `A ⊆ ℕ⁺` satisfies
`sumFreeReciprocalConstant ≤ 67 / 25 = 2.68`, strictly improving Shi-Chun Yang
(*Scientia Sinica Mathematica* 45(3), 2015, pp. 213–232, `R < 2.8570`) by `0.177`,
Y.-G. Chen (*Science China Mathematics* 56(5), 2013, pp. 951–966, `R < 3.0752`),
Levine–O'Sullivan (*Acta Arithmetica* 34(1), 1977, pp. 9–24, `R < 3.9998 < 4`), and
Erdős (*Matematikai Lapok* 13, 1962, pp. 28–38, `R < 103`). -/
def Claim.sumFreeReciprocalConstantAtMost2_68_proved : Prop :=
  sumFreeReciprocalConstant ≤ (67 : ℝ) / 25

/-- **Strict Finite Sum-Free Reciprocal Bound `< 67 / 25 = 2.68`**:
Every finite positive sum-free set `F ⊆ ℕ⁺` satisfies `∑_{x ∈ F} 1 / x < 67 / 25 = 2.68`. -/
def Claim.finiteSumFreeReciprocalSumSub2_68_proved : Prop :=
  ∀ F : Finset ℕ, IsPositiveSumFreeFinset F → finsetReciprocalSum F < (67 : ℝ) / 25

/-- **Upper Bound `R_{a₁ ≥ 2} ≤ 43 / 20 = 2.15` for Sum-Free Sequences with `a₁ ≥ 2`**:
The supremum of `∑'_{a ∈ A} 1 / a` over all positive sum-free sets `A ⊆ ℕ` with minimum element
at least `2` satisfies `sumFreeReciprocalConstantGe2 ≤ 43 / 20 = 2.15`, strictly improving
J.-D. Wu (*Scientia Sinica Mathematica* 44(2), 2014, pp. 117–126, `R_{a₁ ≥ 2} < 2.526`)
by `0.376`. -/
def Claim.restrictedSumFreeReciprocalConstantAtMost2_15_proved : Prop :=
  sumFreeReciprocalConstantGe2 ≤ (43 : ℝ) / 20

end TruthMines.Results.SumFreeSequenceReciprocalSum
