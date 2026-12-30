module

public import TruthMines.Results.MahlerPeriods.Statement
public import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

/-!
# Rational germs and the exponential precision quotient

Connect the rational germ appearing in the existing Mahler statement to
the shared Core exponential approximation spaces.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Filter TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

export TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le
  sampling_of_frequently)

namespace Sampling
export TruthMines.Core.Combinatorics.Words.Sampling (filter free mk)
end Sampling

variable [Sampling]

@[simp] theorem germ_smul (q : ℚ) (x : ℕ → ℚ) : germ (q • x) = q • germ x := rfl

theorem germ_eq_zero {x : ℕ → ℚ} : germ x = 0 ↔ ∀ᶠ n in along, x n = 0 :=
  Germ.coe_eq (g := (0 : ℕ → ℚ))

theorem sample_of_germ_eq_zero {x : ℕ → ℚ} (w : ℝ) (h : germ x = 0) :
    sample w (complexify x) = 0 := by
  apply sample_eq_zero.mpr
  apply mem_growth
  filter_upwards [germ_eq_zero.mp h] with n hn
  simpa [hn] using (scale_pos (-w) n).le

end TruthMines.MahlerPeriods
