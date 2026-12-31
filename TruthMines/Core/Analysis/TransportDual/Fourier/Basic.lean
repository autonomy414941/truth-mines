module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Fourier discrepancy of Euclidean probability laws

The existing pointwise Fourier distance and spherical mean-square
bounds, using the native characteristic function and Haar probability.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

namespace TruthMines.Core.Analysis.FourierTransport

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

def loss (d : ℕ) := (d:ℝ)/2

section Measures

variable {d : ℕ} (μ ν : Measure (Space d))

def error (ξ : Space d) := ‖charFun μ ξ - charFun ν ξ‖

def residual (ξ : Space d) := error μ ν ((2*π) • ξ)

/-- An upper bound for the Fourier distance of order p. This formulation also
accounts for pairs whose distance is infinite. -/
def Uniform (p D : ℝ) : Prop := 0 ≤ D ∧ ∀ ξ, error μ ν ξ ≤ D * ‖ξ‖ ^ p

/-- The weaker condition used in the upper bound. Only the mean square on
each frequency sphere is controlled. -/
structure Angular (p D : ℝ) : Prop where
  nn : 0 ≤ D
  bound : ∀ ξ, (∫ g, error μ ν (turn g ξ)^2 ∂orthHaar d) ≤ (D * ‖ξ‖ ^ p)^2

/-- The real-valued Fourier distance. Use under the hypothesis that some
finite uniform bound exists, as in the equal-barycentre case below. -/
def fourierDistance (p : ℝ) :=
  ⨆ ξ : Space d, error μ ν ξ / ‖ξ‖^p

end Measures

end TruthMines.Core.Analysis.FourierTransport
