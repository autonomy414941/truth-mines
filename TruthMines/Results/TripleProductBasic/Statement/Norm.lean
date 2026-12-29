/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Stabilizer
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaQuotientIntegral

/-!
# Squared norm of the normalized section

The measure uses the complete flag quotients, four free additive
variables and one slice transverse to the split stabilizer.
The formula below characterizes the induced integrals on the
unipotent quotient using the normalized Core Weil measures.
The proof of this comparison uses the radial pushforward on
each factor before and after arbitrary right translation.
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

abbrev BaseFlags := Flags v × (B → LeftUnipotentQuotient 2 v) × Multiplicative ℤ

def projection (g : Gamma v) : BaseFlags v :=
  (fun i => leftUnipotentProjection v (g.1 i),
    fun i => leftUnipotentProjection v (g.2.1 i),g.2.2)

def projected : Measure (BaseFlags v) :=
  (Measure.pi fun _ => leftUnipotentQuotientMeasure 3 v).prod
    ((Measure.pi fun _ => leftUnipotentQuotientMeasure 2 v).prod Measure.count)

/-- The quotient by the unipotent stabilizer. Integrate the four
remaining additive coordinates over each fiber of the projection
onto the six full flag quotients and scalar order. Allow any flag
representatives and any right translation of the integrand. -/
def disintegration : Prop :=
  Function.Surjective (projection v) ∧
  ∀ f : Gamma v → ℝ≥0∞, Measurable f →
    (∀ u h, free u h = 0 → ∀ g, f (upper v u h * g) = f g) →
    ∀ L, Function.RightInverse L (projection v) →
      let F := fun q => ∫⁻ z, f (input v z * L q) ∂freeMeasure v
      Measurable F ∧ ∀ a : Gamma v,
        (∫⁻ c, f (input v c.2 * c.1 * a) ∂density v) = ∫⁻ q, F q ∂projected v

def energy (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖w‖ ^ 2)

/-- Extended squared norm. A competitor is allowed to have infinite norm. -/
def squareNorm (f : Gamma v → ℂ) : ℝ≥0∞ :=
  ∫⁻ c, energy (sample v f c) ∂density v

end Fourier

end TruthMines.Results.TripleProductBasic
