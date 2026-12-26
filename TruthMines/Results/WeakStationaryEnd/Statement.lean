module

public import TruthMines.Results.StationaryPrehorizonClosure.Statement
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Uniform timelikeness on a weak stationary vacuum end

Use stationary coordinates with time generator ∂t, asymptotic lapse one,
and constant limiting shift b ∂z. Thus the limiting metric is
−dt² + dx² + dy² + (dz + b dt)². No condition b < 1 is imposed.
In particular b = 1 would give a flat model with a null translation.
The hypothesis on the actual metric is strict timelikeness, without
a prescribed distance from the null cone.

The end can have arbitrary positive decay order. There is no interior
hypothesis, mass integral, or condition at a horizon.
-/

@[expose] public section
open Filter Set Real
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-- Max radius in the three coordinates on the section. -/
def radius (p : Vec4) : ℝ := max |p 1| (max |p 2| |p 3|)

/-- Flat stationary metric with normalized lapse and a limiting shift
along the third spatial direction. -/
def flat (b : ℝ) (i j : Fin 4) : ℝ :=
  if i = 0 then (if j = 0 then b ^ 2 - 1 else if j = 3 then b else 0)
  else if j = 0 then (if i = 3 then b else 0) else if i = j then 1 else 0

/-- Weak C² falloff in stationary coordinates, written at scale r = exp t
outside the cube of radius r/2. This is O₂(r⁻ᵃ) for some a > 0, with
the constant absorbed by decreasing the exponent. -/
def WeakDecay (g : Sym2Field4) (b : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in atTop, ∀ p : Vec4, exp t ≤ 2 * radius p →
    ∀ i j k l : Fin 4,
      |g p i j - flat b i j| ≤ exp (-a * t) ∧
      |exp t * pderiv4 k (fun q => g q i j) p| ≤ exp (-a * t) ∧
      |exp t ^ 2 * pderiv4 l (pderiv4 k (fun q => g q i j)) p| ≤ exp (-a * t)

/-- On a stationary vacuum end, strict timelikeness outside a compact
spatial set forces the asymptotic translation to be timelike, with a uniform negative bound on the
Killing norm outside a possibly larger compact spatial set. -/
def Claim.timelike_translation : Prop :=
  ∀ (g : Sym2Field4) (R b : ℝ), 0 < R → 0 ≤ b →
    SatisfiesEinsteinVacuum4 g {p | R < radius p} →
    IsKillingField4 timeField g {p | R < radius p} →
    WeakDecay g b →
    (∀ p : Vec4, R < radius p → g p 0 0 < 0) →
    b < 1 ∧ ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, R ≤ D ∧
      ∀ p : Vec4, D ≤ radius p → g p 0 0 ≤ -c

end TruthMines.Results.WeakStationaryEnd
