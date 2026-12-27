/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Integral

/-!
# Convergence before oscillation

For the smaller cone compare Proposition 5.2 and (5.2.6) of
arXiv:2503.21648v3. For rank three the two shifts are s/3 and
s/6. The phase has modulus one and the outer angular measure has
mass one. This leaves an ordinary product measure on the chart.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

def volume : Measure (Domain v) :=
  (angularHaar v).prod ((tensorHaar v).prod (unitAdditiveHaar v))

def onChart (f : Section v) (x : Base) (z : Domain v) : ℂ :=
  f x z.1 z.2.1 z.2.2

def fiberNorm (f : Section v) (x : Base) : ℝ :=
  ∫ z, ‖onChart v f x z‖ ∂volume v

/-- Absolute integrals, without using oscillatory cancellation. -/
def absolute (f : Section v) (P : Parameters) (α : Satake) (W : Functions v) : Prop :=
  Summable (fun t : Base × ℤ => ‖weight v P α W t.1 t.2‖ * fiberNorm v f t.1)

/-- A quantitative sufficient cone. The common slack θ can approach
one from below. With R fixed the conditions on the four arguments
are open, since u is determined by the first equation. -/
def Parameters.integralCone (P : Parameters) (S : ℝ) : Prop :=
  (∀ i, P.Y i ≠ 0) ∧
    ∃ r R u θ : ℝ, 0 ≤ r ∧ r < R ∧ (∀ i a, ‖P.D i a‖ ≤ r) ∧
      0 < u ∧ 0 < θ ∧ θ < 1 ∧ u ^ 6 ≤ θ ∧
      ‖P.X‖ * R ^ 3 = u ^ 6 ∧
      (∀ i, ‖P.Y i‖ * R ≤ θ ^ 3 * u ^ 2) ∧
      ∀ i, ‖P.Z S i‖ * S * R ^ 2 ≤ θ ^ 3 * u

end TruthMines.Results.TripleProductBasic
