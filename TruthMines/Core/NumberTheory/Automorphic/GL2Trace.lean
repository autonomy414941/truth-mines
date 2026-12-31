/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Basic.Real.Basic

/-! # Normalized trace polynomials of two-dimensional parameters

Shared pointwise trace polynomials used in the fourfold and mixed
symmetric-power tensor systems. The polynomials are defined for arbitrary
real inputs. For the automorphic interpretation, at a unitary unramified
parameter with eigenvalues α, β, the dual-multiset identity gives
x = |α + β|² = 2 + α/β + β/α. Thus the normalized adjoint and fourth
symmetric-power traces are x - 1 and x² - 3x + 1, and the squared absolute
trace at the squared parameter is (x - 2)². Individual eigenvalues need
not have modulus one (see `papers/fourfold/main.tex`, §4).
-/
@[expose] public noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.GL2Trace

variable {ι : Type}

/-- The normalized second symmetric power. -/
def adj (x : ι → ℝ) (j : ι) : ℝ := x j - 1

/-- The normalized fourth symmetric power. -/
def fourth (x : ι → ℝ) (j : ι) : ℝ := x j ^ 2 - 3 * x j + 1

/-- Squared-parameter trace polynomial in the unitary normalization above. -/
def doubled (x : ι → ℝ) (j : ι) : ℝ := (x j - 2) ^ 2

end TruthMines.Core.NumberTheory.Automorphic.GL2Trace
