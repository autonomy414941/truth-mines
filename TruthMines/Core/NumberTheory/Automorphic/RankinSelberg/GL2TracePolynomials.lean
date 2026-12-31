/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Basic

/-! # Normalized trace polynomials of two-dimensional parameters

Shared pointwise trace polynomials used in the fourfold and mixed
symmetric-power tensor systems. The variable is the squared absolute
trace of the original two-dimensional parameter.
-/
@[expose] public noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace

variable {ι : Type}

/-- The normalized second symmetric power. -/
def adj (x : ι → ℝ) (j : ι) : ℝ := x j - 1

/-- The normalized fourth symmetric power. -/
def fourth (x : ι → ℝ) (j : ι) : ℝ := x j ^ 2 - 3 * x j + 1

/-- Replacing a two-dimensional local parameter by its square. -/
def doubled (x : ι → ℝ) (j : ι) : ℝ := (x j - 2) ^ 2

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace
