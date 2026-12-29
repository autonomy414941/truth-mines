/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Stabilizer
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaQuotientIntegral

/-!
# Squared norm of the normalized section

The measure uses the complete flag quotients, four free additive
variables and one slice transverse to the split stabilizer.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

/-- A measure on representatives for N backslash GL(n).
Its pushforward is the normalized Weil quotient measure. -/
def radialMeasure (n : ℕ) : Measure (FinitePlaceGL n v) :=
  Measure.sum fun m : Fin n → ℤ =>
    ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m)) •
      ((finitePlaceSphericalHaar n v).restrict (finitePlaceIntegralSubgroup n v)).map
        (fun k => iwasawaDiagonal v m * k)

def flagMeasure : Measure (Gamma v) :=
  (Measure.pi fun _ => radialMeasure v 3).prod
    ((Measure.pi fun _ => radialMeasure v 2).prod Measure.count)

def freeMeasure : Measure (Free v) := (tensorHaar v).prod (unitAdditiveHaar v)

abbrev Coordinates := Gamma v × Free v

def density : Measure (Coordinates v) := (flagMeasure v).prod (freeMeasure v)

/-- Grade zero removes the remaining split torus of the stabilizer.
The resulting section is sampled before quotienting by null sets. -/
def sample (f : Gamma v → ℂ) (c : Coordinates v) : ℂ :=
  if grade v c.1 = 0 then f (input v c.2 * c.1) else 0

def energy (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖w‖ ^ 2)

/-- Extended squared norm. A competitor is allowed to have infinite norm. -/
def squareNorm (f : Gamma v → ℂ) : ℝ≥0∞ :=
  ∫⁻ c, energy (sample v f c) ∂density v

end Fourier

end TruthMines.Results.TripleProductBasic
