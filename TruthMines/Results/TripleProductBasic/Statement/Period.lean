/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Norm

/-!
# The Whittaker period on the full effective group

Use the first line of the zeta integral in §5.2 of [G]. The
effective group includes the scalar modulo units. The subgroup
with free coordinates zero contains the top radical and the three
matched short shears with sum zero.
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

/-- The character η of (5.2.1) in the effective group coordinates.
For X and Y at shifts by 1/2 the extra square root to the power
ord ν accounts for all four shifts. -/
def eta (P : Parameters) (g : Gamma v) : ℂ :=
  P.X ^ (g.2.2.toAdd - order v g) *
    (∏ i, P.Y i ^ (order v g - g.2.2.toAdd - v.ord (Gn.det (g.2.1 i)))) *
    (rootQ v : ℂ) ^ grade v g

/-- The integrand before passing to a torus. The GL₁ characters
cancel the central factors from absorbing g' in the group variables. -/
def period (P : Parameters) (W : Functions v) (b : Physical v) (g : Gamma v) : ℂ :=
  eta v P g * generator v b g * ∏ i, W i (g.1 i)

/-- Left quotient by the unipotent stabilizer. There is no
restriction on the order of the similitude in this integral. -/
def onGroup (H : Gamma v → ℂ) (c : Coordinates v) : ℂ :=
  H (input v c.2 * c.1)

def groupFormula (P : Parameters) (W : Functions v) (A : Weights) (H : Gamma v → ℂ) : Prop :=
  (∀ u h, free u h = 0 → ∀ g, H (upper v u h * g) = H g) ∧
  (∀ k g, H (g * pack v k) = H g) ∧
  (P.integralCone (rootQ v) →
    Integrable (onGroup v H) (density v) ∧
    (∫ c, onGroup v H c ∂density v) = P.euler (rootQ v) A * ∏ i, W i 1)

variable {v}

/-- Normalized period tests on finite-order Satake data only.
All nine inverse roots have common finite multiplicative order
in the sense that a single positive exponent kills them all.
There is no norm or chart condition in the test. -/
def torsionTests (χ : Scale v) (A : Weights) (b : Physical v) : Prop :=
  ∀ (α : Satake) (W : Functions v), unramified v (opposite v χ) α W → (∀ i, W i 1 = 1) →
    ∀ P : Parameters, (∀ i j, P.D i j = (α i j : ℂ)⁻¹) → IsOfFinOrder P.D →
      P.integralCone (rootQ v) →
      Integrable (onGroup v (period v P W b)) (Fourier.density v) ∧
      (∫ c, onGroup v (period v P W b) c ∂Fourier.density v) = P.euler (rootQ v) A

end Fourier

end TruthMines.Results.TripleProductBasic
