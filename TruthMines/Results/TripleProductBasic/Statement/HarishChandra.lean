/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Quotient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The rank-three Harish-Chandra majorant

Use (4.2.4) with the paired-row action of (3.4.4), as in the
proof of Lemma 6.6. In the sum coordinate the integral-frame Y factor is
q^(∑ Tᵢ/2). This agrees with the diagonal convention when 3 is
a unit. In (4.2.6) take z = π^a, t₁ = π^(-2a-b),
t₃ = π^(a-b). This leaves the genuine GL₂ spherical average in
(4.2.7). We use an explicit normalized logarithmic height.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)


namespace HC

def lowerMatrix (m : ℤ) (y : LocalField v) : FinitePlaceGL 2 v :=
  Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) y *
    Gn.diag ![1,v.uniformizer ^ m]

/-- The normalized principal-series vector of trivial Satake
parameter is positive. Use its norm to keep the integral real. -/
def spherical (g : FinitePlaceGL 2 v) : ℝ :=
  ‖(normalizedSphericalVector v (1 : Fin 2 → ℂˣ)).valueAt v 1 g‖

def xiTwo (g : FinitePlaceGL 2 v) : ℝ :=
  ∫ k in (finitePlaceIntegralSubgroup 2 v : Set (FinitePlaceGL 2 v)),
    spherical v (k * g) ∂finitePlaceSphericalHaar 2 v

def xi (x : Base) (y : Triple v) : ℝ :=
  Real.sqrt (rootQ v ^ (∑ i, (2 * (x.T i : ℤ) + 5 * x.a i + 7 * x.b i)) *
    ∏ i, xiTwo v (lowerMatrix v ((x.b i : ℤ) - x.a i) (y i)))

def sigma (x : Base) : ℝ :=
  1 + x.mass * Real.log (v.asIdeal.absNorm : ℝ)

/-- Rapid decay on the integral frame after reinserting the physical
Plücker density. The constant becomes one at a threshold independent
of the place, the field and all six auxiliary weights. -/
def rapid (cutoff : ℕ → ℝ) (f : Section v) : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ (cutoff D ≤ rootQ v → C = 1) ∧
    ∀ x w y d, rootQ v ^ (-(∑ i, (x.κ i : ℤ))) * ‖f x w y d‖ * sigma v x ^ D ≤
      C * xi v x y

end HC

end TruthMines.Results.TripleProductBasic
