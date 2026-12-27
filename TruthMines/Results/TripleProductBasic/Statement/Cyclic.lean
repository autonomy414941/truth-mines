/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Action
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaQuotientIntegral
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hilbert norm and the orbit of the basic vector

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

def shift (f : Gamma v → ℂ) (g : Gamma v) : Gamma v → ℂ := fun x => f (x*g)

abbrev Space := Lp ℂ 2 (density v)

def vector (f : Gamma v → ℂ) (g : Gamma v) : Space v :=
  if h : MemLp (sample v (shift v f g)) 2 (density v)
  then h.toLp _ else 0

/-- Closed cyclic representation of the unitarily normalized generator. -/
def cyclic (f : Gamma v → ℂ) : Submodule ℂ (Space v) :=
  (Submodule.span ℂ (Set.range (vector v f))).topologicalClosure

/-- The Fourier involution on the cyclic representation, including
its values on every group translate. -/
def fixedGenerator (b : Physical v) : Prop :=
  let f := generator v b
  (∀ g, MemLp (sample v (shift v f g)) 2 (density v)) ∧
  vector v f 1 ≠ 0 ∧
  ∃ L : cyclic v f ≃ₗᵢ[ℂ] cyclic v f, Function.Involutive L ∧
    ∀ g (x : cyclic v f), x.val = vector v f g → (L x).val = vector v f (theta v g)

end Fourier

end TruthMines.Results.TripleProductBasic
