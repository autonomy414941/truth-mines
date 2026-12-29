module

public import TruthMines.Results.SquarefulTriples.Small

/-!
# Comparing each large block with its own auxiliary height

Specializes `TruthMines.Core.NumberTheory.Campana.Comparison` at `τ = 1/2`
and `L = Form.cost`.
-/

open Finset Real
open TruthMines.Core.NumberTheory.Campana (Comparison)

@[expose] public noncomputable section

namespace SquarefulTriples

variable {C η : ℝ}

lemma MassBound.comparison (h : MassBound C η) (hC : 0 < C) (hη : 0 < η) :
    Comparison (fun T f => mass (T ^ 36) f) Form.coefficient Form.cost C η (1 / 2) := by
  refine ⟨fun T f => mass_nonneg (T ^ 36) f, Form.coefficient_nonneg, Form.cost_pos,
    hC, hη, by norm_num, fun hT hS => small hT hS, fun T D hT hD S hS => ?_⟩
  have he := h (T ^ 36) D (one_le_pow₀ hT) hD S hS
  have hp : (T ^ 36) ^ (η / 36) = T ^ η := by
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hT),
      show (↑(36 : ℕ) : ℝ) * (η / 36) = η by norm_num; ring]
  rwa [hp, Real.sqrt_eq_rpow] at he

end SquarefulTriples
