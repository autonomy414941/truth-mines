module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Gaussian sums on a finite configuration

The control factor is a supremum of *real* Gaussian Rayleigh quotients.
No separation, periodicity or integrality is imposed on the configuration.
-/

@[expose] public section
open Real
noncomputable section

namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Real Gaussian with inverse scale `t`. -/
def gauss (t : ℝ) (x : E) : ℝ := Real.exp (-π * t * ‖x‖ ^ 2)

/-- Nonnegative weighted pair sum, including the diagonal. -/
def energy (X : ι → E) (t : ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * u j * gauss t (X i - X j)

/-- The least real Gaussian control factor at half-dimension `m`, floored at one.
The zero vector contributes zero by the convention for division in `ℝ`. -/
def control (X : ι → E) (m : ℕ) : ℝ :=
  sSup (insert 1 {r : ℝ | ∃ (t : ℝ) (u : ι → ℝ), 0 < t ∧ (∀ i, 0 ≤ u i) ∧
    r = energy X t u / ((1 + (t⁻¹) ^ m) * ∑ i, (u i) ^ 2)})

/-- The unnormalized complex Gaussian sum over ordered pairs. -/
def theta (X : ι → E) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, Complex.exp (-(π : ℂ) * z * (‖X i - X j‖ : ℂ) ^ 2)

end SpherePackingArc
