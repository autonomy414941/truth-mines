module

public import TruthMines.PostHocOraclePowerLoss.Menu
public import TruthMines.PostHocOraclePowerLoss.UnitInterval
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Classes of simple experiments in the minimax comparison -/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

namespace TruthMines.PostHocOraclePowerLoss

open TruthMines.Core.NeymanPearson

/-- Attainable optimal losses with an arbitrary observation space and equivalent laws. -/
def experimentLosses (A : Set ℝ) : Set ℝ :=
  {v | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P Q : Measure Ω),
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧ Q ≪ P ∧ optimalLoss A P Q = v}

/-- A null atom of mass zero allows experiments with fewer than three observations. -/
def threePointLosses (A : Set ℝ) : Set ℝ :=
  {v | ∃ P Q : Measure (Fin 3), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
    P ≪ Q ∧ Q ≪ P ∧ optimalLoss A P Q = v}

/-- Uniform null and a strictly decreasing, positive, smooth alternative density on [0,1]. -/
def smoothLosses (A : Set ℝ) : Set ℝ :=
  {v | ∃ (f : ℝ → ℝ), ContDiffOn ℝ ∞ f (Icc 0 1) ∧ StrictAntiOn f (Icc 0 1) ∧
    (∀ x ∈ Icc 0 1, 0 < f x) ∧
    let Q := unitLaw.withDensity fun x => ENNReal.ofReal (f x)
    IsProbabilityMeasure Q ∧ unitLaw ≪ Q ∧ Q ≪ unitLaw ∧ optimalLoss A unitLaw Q = v}

lemma threePoint_subset (A : Set ℝ) : threePointLosses A ⊆ experimentLosses A := by
  rintro _ ⟨P, Q, hp, hq, hpq, hqp, rfl⟩
  exact ⟨Fin 3, inferInstance, P, Q, hp, hq, hpq, hqp, rfl⟩

lemma smooth_subset (A : Set ℝ) : smoothLosses A ⊆ experimentLosses A := by
  rintro _ ⟨f, _, _, _, hq, hpq, hqp, rfl⟩
  exact ⟨ℝ, inferInstance, unitLaw, _, inferInstance, hq, hpq, hqp, rfl⟩

lemma optimalLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set ℝ}
    (hne : A.Nonempty) (hA : A ⊆ Ioc 0 1) : 0 ≤ optimalLoss A P Q :=
  le_optimalLoss fun _ hE => menuLoss_nonneg hne hA hE

lemma threePoint_nonempty (A : Set ℝ) : (threePointLosses A).Nonempty := by
  let P := Measure.dirac (0 : Fin 3)
  exact ⟨_, P, P, inferInstance, inferInstance, Measure.AbsolutelyContinuous.rfl,
    Measure.AbsolutelyContinuous.rfl, rfl⟩

end TruthMines.PostHocOraclePowerLoss
