module

public import TruthMines.Core.Probability.NeymanPearson
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Statement: Minimax power loss for post-hoc significance levels

States `Claim.postHocMinimaxPowerLoss` and `Claim.postHocSimultaneousPowerBound`:
choosing a single e-value for a menu `A ⊆ (0, 1]` incurs exact minimax power loss
`(1 - sInf A / sSup A) / 4`, attained across arbitrary experiments, three-point
experiments, and smooth monotone alternatives on `[0, 1]`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

namespace TruthMines.Results.PostHocOraclePowerLoss

open TruthMines.Core.Probability.NeymanPearson

/-- An e-value has null expectation at most one. -/
def IsScore {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Ω → ℝ) : Prop :=
  Measurable E ∧ (∀ x, 0 ≤ E x) ∧ Integrable E P ∧ (∫ x, E x ∂P) ≤ 1

/-- Power when the level is chosen after the score has been fixed. -/
noncomputable def power {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (E : Ω → ℝ) (α : ℝ) : ℝ :=
  ∫ x, min 1 (α * E x) ∂Q

/-- Worst absolute power loss across the offered levels for a fixed score. -/
noncomputable def menuLoss {Ω : Type*} [MeasurableSpace Ω]
    (A : Set ℝ) (P Q : Measure Ω) (E : Ω → ℝ) : ℝ :=
  sSup ((fun α => oracle P Q α - power Q E α) '' A)

/-- The analyst chooses a single score before the level is selected. -/
noncomputable def optimalLoss {Ω : Type*} [MeasurableSpace Ω]
    (A : Set ℝ) (P Q : Measure Ω) : ℝ :=
  sInf (menuLoss A P Q '' {E | IsScore P E})

/-- Uniform null law on the closed unit interval, realized on the Borel line. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

/-- Attainable optimal losses with an arbitrary observation space and equivalent laws. -/
def experimentLosses (A : Set ℝ) : Set ℝ :=
  {v | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P Q : Measure Ω),
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧ Q ≪ P ∧ optimalLoss A P Q = v}

/-- A null atom of mass zero allows experiments with fewer than three observations. -/
def threePointLosses (A : Set ℝ) : Set ℝ :=
  {v | ∃ P Q : Measure (Fin 3), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
    P ≪ Q ∧ Q ≪ P ∧ optimalLoss A P Q = v}

/-- Uniform null and a strictly decreasing, positive, smooth alternative density on `[0, 1]`. -/
def smoothLosses (A : Set ℝ) : Set ℝ :=
  {v | ∃ (f : ℝ → ℝ), ContDiffOn ℝ ∞ f (Icc 0 1) ∧ StrictAntiOn f (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, 0 < f x) ∧
    let Q := unitLaw.withDensity fun x => ENNReal.ofReal (f x)
    IsProbabilityMeasure Q ∧ unitLaw ≪ Q ∧ Q ≪ unitLaw ∧ optimalLoss A unitLaw Q = v}

/-- Choosing a single e-value for a menu incurs exactly one quarter of its relative
width in minimax power. Both restricted classes attain the same supremum. -/
def Claim.postHocMinimaxPowerLoss : Prop :=
  ∀ A : Set ℝ, A.Nonempty → A ⊆ Ioc 0 1 →
    sSup (experimentLosses A) = (1 - sInf A / sSup A) / 4 ∧
    sSup (threePointLosses A) = (1 - sInf A / sSup A) / 4 ∧
    sSup (smoothLosses A) = (1 - sInf A / sSup A) / 4

/-- The score is chosen once for the whole interval. The bound at a particular level
depends on the oracle power at the upper endpoint. The likelihood ratio itself works
on the full interval of positive levels. -/
def Claim.postHocSimultaneousPowerBound : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q], Q ≪ P →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → 0 < b → b ≤ 1 →
      ∃ E, IsScore P E ∧ (a = 0 → b = 1 → E = likelihood P Q) ∧
        ∀ α, 0 < α → a ≤ α → α ≤ b →
          0 ≤ oracle P Q α - power Q E α ∧
          oracle P Q α - power Q E α ≤ oracle P Q b / 4 * max (1 - α / b) (1 - a / α)

end TruthMines.Results.PostHocOraclePowerLoss
