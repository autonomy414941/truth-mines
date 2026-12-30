module

public import TruthMines.Core.InformationTheory.UniformAverage
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Finite uniform averages for binary multiplying channel coding

Reuses Mathlib uniform expectation, event indicators, and weak-law concentration `typical` from
`TruthMines.Core.InformationTheory.UniformAverage`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset TruthMines.Core.InformationTheory.UniformAverage

variable {α : Type} [Fintype α]

theorem avg_ind_eq (p : α → Prop) [DecidablePred p] :
    avg (fun a ↦ ind (p a)) = (#{a | p a} : ℝ) / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  rw [← sum_boole]
  exact sum_congr rfl fun i _ ↦ by by_cases h : p i <;> simp [h]

end TruthMines.BMC
