-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.JetMat
public import TruthMines.Core.NumberTheory.Transcendence.MatrixApprox.Height

/-! # Height of jet matrices -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence

open Matrix MatrixApprox Arith Emb

variable {K I J X : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Control the height by a family containing the relevant coefficients. -/
lemma jetMat_height {n : ℕ} {f : Matrix I J (PowerSeries K)} {x : X → K}
    (hx : (Set.range x).Finite)
    (h : ∀ i j m, m < n → PowerSeries.coeff m (f i j) ∈ Set.range x) :
    SmallHeight (affineHeight x) (jetMat n f) := by
  refine ⟨_, Budget.logsAff hx, ?_⟩
  intro v _ i j
  simp only [jetMat_apply]
  split
  · obtain ⟨a, ha⟩ := h i.1 j.1 (i.2 - j.2 : ℕ) (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)
    rw [← ha]
    exact v.abv_le_exp_logsAff hx a
  · rw [map_zero]
    positivity

end TruthMines.Core.NumberTheory.Transcendence
