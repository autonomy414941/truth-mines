import TruthMines.Frontier
import TruthMines.PostHocOraclePowerLoss.Minimax

/-! # Exact post-hoc power loss for simple experiments -/

open Set MeasureTheory

namespace TruthMines.PostHocOraclePowerLoss

open TruthMines.Core.NeymanPearson

/-- Choosing a single e-value for a menu incurs exactly one quarter of its relative
width in minimax power. Both restricted classes attain the same supremum. -/
@[open_question, search_keys "post-hoc oracle power loss" "randomized e-values" "Neyman–Pearson"]
def PostHocMinimaxPowerLoss : Prop :=
  ∀ A : Set ℝ, A.Nonempty → A ⊆ Ioc 0 1 →
    sSup (experimentLosses A) = (1 - sInf A / sSup A) / 4 ∧
    sSup (threePointLosses A) = (1 - sInf A / sSup A) / 4 ∧
    sSup (smoothLosses A) = (1 - sInf A / sSup A) / 4

theorem postHocMinimaxPowerLoss_proved : PostHocMinimaxPowerLoss :=
  fun _ hne hA => minimax_eq hne hA

/-- The score is chosen once for the whole interval. The bound at a particular level
depends on the oracle power at the upper endpoint. The likelihood ratio itself works
on the full interval of positive levels. -/
@[open_question, search_keys "post-hoc e-value" "simultaneous oracle power bound" "likelihood ratio"]
def PostHocSimultaneousPowerBound : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q], Q ≪ P →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → 0 < b → b ≤ 1 →
      ∃ E, IsScore P E ∧ (a = 0 → b = 1 → E = likelihood P Q) ∧
        ∀ α, 0 < α → a ≤ α → α ≤ b →
          0 ≤ oracle P Q α - power Q E α ∧
          oracle P Q α - power Q E α ≤ oracle P Q b / 4 * max (1 - α/b) (1 - a/α)

theorem postHocSimultaneousPowerBound_proved : PostHocSimultaneousPowerBound :=
  fun _ _ P Q _ _ h _ _ => simultaneous_score P Q h

end TruthMines.PostHocOraclePowerLoss
