import TruthMines.Frontier
import TruthMines.DivisibleGroupWordEquations.Basic

/-! # Universal word equations in uniquely divisible groups -/

namespace TruthMines.DivisibleGroupWordEquations

/-- Conjecture 1.4 of Hillar, Levine and Rhea: a word `w(X, A)` is totally decomposable
exactly when `w(X, A) = B` has a unique solution in every uniquely divisible group, exactly
when it always has a solution there, exactly when it always has a solution in uniquely
divisible metabelian groups, exactly when one radical expression solves it, and exactly when
it is solvable in the free uniquely divisible group on `A` and `B`. -/
@[open_question, search_keys "Hillar Levine Rhea" "totally decomposable" "uniquely divisible group"
  "equations solvable by radicals"]
def HillarLevineRheaConjecture : Prop :=
  ∀ w : Word,
    [IsTotallyDecomposable w,
      ∀ (G : Type) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃! x : G, w.eval x a = b,
      ∀ (G : Type) [Group G], IsUniquelyDivisible G → ∀ a b : G, ∃ x : G, w.eval x a = b,
      ∀ (G : Type) [Group G], IsUniquelyDivisible G → derivedSeries G 2 = ⊥ →
        ∀ a b : G, ∃ x : G, w.eval x a = b,
      AdmitsRadicalSolution.{0} w,
      ∃ x : FreeUniquelyDivisibleGroup,
        w.eval x FreeUniquelyDivisibleGroup.genA = FreeUniquelyDivisibleGroup.genB].TFAE

theorem hillarLevineRheaConjecture_proved : HillarLevineRheaConjecture :=
  fun w => hillar_levine_rhea_tfae.{0} w

/-- Every word that is not totally decomposable already fails to be universal in some
uniquely divisible metabelian group. -/
@[open_question, search_keys "Hillar Levine Rhea" "metabelian" "uniquely divisible group"]
def NonDecomposableMetabelianObstruction : Prop :=
  ∀ w : Word, ¬ IsTotallyDecomposable w →
    ∃ (G : Type) (_ : Group G), IsUniquelyDivisible G ∧ derivedSeries G 2 = ⊥ ∧
      ∃ a b : G, ∀ x : G, w.eval x a ≠ b

theorem nonDecomposableMetabelianObstruction_proved : NonDecomposableMetabelianObstruction :=
  fun _ hw => metabelian_counterexample_of_not_totallyDecomposable hw

end TruthMines.DivisibleGroupWordEquations
