module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Artin
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Analytic.Order

/-!
# The two parts of Fesenko's first calculation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField NumberField.InfinitePlace
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

variable (K : Type) [Field K] [NumberField K]

/-- Completed horizontal contribution for h ordinary K-sections at
argument s/2, with the s-independent positive constant suppressed. -/
def horizontal (h : ℕ) (s : ℂ) : ℂ :=
  let z := s/2
  (((|discr K| : ℤ) : ℂ)^(z/2) *
    Complex.Gammaℝ z ^ nrRealPlaces K * Complex.Gammaℂ z ^ nrComplexPlaces K *
    meromorphicZeta (poleCleared K) z)^(2*h)

variable {J : ℕ}

/-- The norms are repeated once per extra split component. -/
def components (q : Fin J → ℕ) (s : ℂ) : ℂ :=
  ∏ i, (1 - (q i : ℂ)^(1-s))

/-- Vertical calculation with the unit contribution ζ_K(s-1)^2 removed. -/
def unitCorrected (c : ℝ) (q : Fin J → ℕ) (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  (c : ℂ)^(1-s) * (meromorphicZeta (poleCleared K) s /
    (components q s * F s))^2

/-- The complete vertical part c^(1-s) ζ_surface(s)^2. -/
def vertical (c : ℝ) (q : Fin J → ℕ) (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  unitCorrected K c q F s * (meromorphicZeta (poleCleared K) (s-1))^2


end TruthMines.Results.FesenkoCentralZeros
