/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.CubeMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exact disjoint-shell integration for the true integer row law. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set NumberField
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Row" => Fin (n + 1) → Fv

theorem rowShell_measurable (n e : ℕ) : MeasurableSet (rowShell v n e) :=
  (rowBall_measurable v n e).diff (rowBall_measurable v n (e + 1))

theorem rowBall_subset_zero (n e : ℕ) : rowBall v n e ⊆ rowBall v n 0 := by
  induction e with
  | zero => exact Set.Subset.rfl
  | succ e ih => exact (rowBall_next_subset v n e).trans ih

theorem rowShell_subset_zero (n e : ℕ) : rowShell v n e ⊆ rowBall v n 0 :=
  Set.sdiff_subset.trans (rowBall_subset_zero v n e)

theorem zero_mem_rowBall (n e : ℕ) : (0 : Fin n → Fv) ∈ rowBall v n e := by
  intro i _
  change (0 : Fv) ∈ coordinateBall v e
  rw [coordinateBall_eq_closedBall]
  exact mem_closedBall_self (zpow_nonneg (zero_lt_one.trans v.one_lt_step).le _)

theorem rowShell_ne_zero {r : Fin n → Fv} {e : ℕ} (h : r ∈ rowShell v n e) : r ≠ 0 := by
  intro hr
  subst r
  exact h.2 (zero_mem_rowBall v n (e + 1))

theorem rowShell_pairwise (n : ℕ) :
    Pairwise (fun i j : ℕ => Disjoint (rowShell v (n + 1) i) (rowShell v (n + 1) j)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro r hi hj
  obtain ⟨e, _, he⟩ := existsUnique_rowShell_of_integral v r
    (rowShell_ne_zero v hi) (rowShell_subset_zero v (n + 1) i hi)
  exact hij ((he i hi).trans (he j hj).symm)

private theorem indicator_shell_union_ae {E : Type*} [Zero E] (F : Row → E) (h₀ : F 0 = 0) :
    (⋃ e : ℕ, rowShell v (n + 1) e).indicator F =ᵐ[rowUnitProbability v (n + 1)] F := by
  have hAE : ∀ᵐ r ∂rowUnitProbability v (n + 1), r ∈ rowBall v (n + 1) 0 :=
    ae_restrict_mem (rowBall_measurable v (n + 1) 0)
  filter_upwards [hAE] with r hr
  by_cases h : r = 0
  · subst r
    simp [h₀]
  · obtain ⟨e, he, _⟩ := existsUnique_rowShell_of_integral v r h hr
    exact indicator_of_mem (mem_iUnion.2 ⟨e,he⟩) F

/-- Decomposition of a nonnegative integral into exact valuation shells.
The omitted zero row contributes zero by the displayed hypothesis. -/
theorem lintegral_rowUnitProbability_eq_shell_tsum (F : Row → ℝ≥0∞) (h₀ : F 0 = 0) :
    (∫⁻ r, F r ∂rowUnitProbability v (n + 1)) =
      ∑' e : ℕ, ∫⁻ r in rowShell v (n + 1) e, F r ∂rowUnitProbability v (n + 1) := by
  rw [← lintegral_iUnion (rowShell_measurable v (n + 1)) (rowShell_pairwise v n),
    ← lintegral_indicator (MeasurableSet.iUnion (rowShell_measurable v (n + 1)))]
  exact lintegral_congr_ae (indicator_shell_union_ae v F h₀).symm

/-- The analogous Bochner sum follows only after absolute integrability. -/
theorem integral_rowUnitProbability_eq_shell_tsum (F : Row → ℂ) (h₀ : F 0 = 0)
    (h : Integrable F (rowUnitProbability v (n + 1))) :
    (∫ r, F r ∂rowUnitProbability v (n + 1)) =
      ∑' e : ℕ, ∫ r in rowShell v (n + 1) e, F r ∂rowUnitProbability v (n + 1) := by
  rw [← integral_iUnion (rowShell_measurable v (n + 1)) (rowShell_pairwise v n) h.integrableOn,
    ← integral_indicator (MeasurableSet.iUnion (rowShell_measurable v (n + 1)))]
  exact integral_congr_ae (indicator_shell_union_ae v F h₀).symm

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
