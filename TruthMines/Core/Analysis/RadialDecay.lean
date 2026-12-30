module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Polynomial radial decay and its integrability threshold
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace TruthMines.Core.Analysis.RadialDecay

def cap (n : ℕ) (ε r : ℝ) := ((1+(r/ε)^2)^n)⁻¹

lemma cap_nonneg (n : ℕ) (ε r : ℝ) : 0 ≤ cap n ε r := by unfold cap; positivity

lemma cap_le_one (n : ℕ) (ε r : ℝ) : cap n ε r ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integrable_decay {k : ℕ} (hk : Module.finrank ℝ E < 2*k) :
    Integrable (fun x : E => ((1+‖x‖^2)^k)⁻¹) := by
  have ht : (Module.finrank ℝ E : ℝ) < 2*(k:ℝ) := by exact_mod_cast hk
  refine (integrable_rpow_neg_one_add_norm_sq ht).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [show -(2*(k:ℝ))/2 = -(k:ℝ) by ring, Real.rpow_neg (by positivity), Real.rpow_natCast]

end TruthMines.Core.Analysis.RadialDecay
