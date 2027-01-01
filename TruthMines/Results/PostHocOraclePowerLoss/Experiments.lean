module

public import TruthMines.Results.PostHocOraclePowerLoss.Menu
public import TruthMines.Results.PostHocOraclePowerLoss.UnitInterval
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Classes of simple experiments in the minimax comparison -/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

namespace TruthMines.Results.PostHocOraclePowerLoss

open TruthMines.Core.Probability.NeymanPearson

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

end TruthMines.Results.PostHocOraclePowerLoss
