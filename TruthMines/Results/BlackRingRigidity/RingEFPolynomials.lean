/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingPositivePolynomials
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact pole-cancellation polynomial for the actual ingoing radial
coefficient in the frozen reference metric. Together with the positive
latitude/ring block polynomials, this is the coefficient identity needed
for the canonical-chart pullback. -/

@[expose] public noncomputable section
namespace TruthMines.Results.BlackRingRigidity.RingModel

def rawF (ν z : ℝ) := 1+2*ν*z+ν^2

def radialQuotient (ν ξ η : ℝ) : ℝ := ν ^ 2 * (
    ν ^ 5 * η ^ 5 - 3 * ν ^ 5 * η ^ 3 + 4 * ν ^ 5 * η - 2 * ν ^ 5 +
    2 * ν ^ 4 * ξ ^ 2 * η ^ 4 - 4 * ν ^ 4 * ξ ^ 2 * η ^ 2 + 4 * ν ^ 4 * ξ ^ 2 -
    4 * ν ^ 4 * ξ * η ^ 3 + 8 * ν ^ 4 * ξ * η - 8 * ν ^ 4 * ξ +
    ν ^ 4 * η ^ 4 - ν ^ 4 * η ^ 2 + 2 * ν ^ 4 * η -
    4 * ν ^ 3 * ξ ^ 2 * η ^ 3 + 8 * ν ^ 3 * ξ ^ 2 * η - 4 * ν ^ 3 * ξ ^ 2 +
    4 * ν ^ 3 * ξ * η ^ 4 - 4 * ν ^ 3 * ξ * η ^ 2 - ν ^ 3 * η ^ 5 + ν ^ 3 * η +
    4 * ν ^ 2 * ξ ^ 2 * η ^ 2 - 8 * ν ^ 2 * ξ ^ 2 - 4 * ν ^ 2 * ξ * η ^ 3 +
    4 * ν ^ 2 * ξ * η + 8 * ν ^ 2 * ξ + ν ^ 2 * η ^ 4 - 4 * ν ^ 2 * η - ν ^ 2 -
    4 * ν * ξ ^ 2 * η + 4 * ν * ξ ^ 2 + 4 * ν * ξ * η ^ 2 - 4 * ν * ξ -
    ν * η ^ 3 - ν * η + 2 * ν + 2 * ξ ^ 2 - 4 * ξ * η + η ^ 2 + 2 * η - 1)

def etaNumerator (ν ξ η : ℝ) : ℝ :=
  (rawF ν ξ)^2*(1-ν)^4*(1+ν)*(1+ν*η) -
  2*rawF ν η*ν^6*(1+η)^2*(ξ-η)^2*(1+ν)*(η^2-1) +
  4*ν^7*(1+ν)^2*(1+η)^3*(ξ-η)^2*(η^2-1) -
  psiPositivePoly ν ξ η*ν^6*(1+η)^3*(η^2-1)

/-- The genuine cancellation before division by the horizon factor,
including every term of the specified radial quotient. -/
theorem radialQuotient_identity (ν ξ η : ℝ) :
    (radialQuotient ν ξ η*(1+η) -
      psiPositivePoly ν ξ η*(1-ν)^2*(1+ν))*(1+ν*η)^2*(1-ν) =
      etaNumerator ν ξ η*(η-1) := by
  unfold radialQuotient psiPositivePoly etaNumerator rawF
  ring

def efBt (ν η : ℝ) :=
  Real.sqrt (2/(1-ν))*ν^3*(η+1)/((ν-1)^2*(1+ν*η))

def efBψ (ν η : ℝ) :=
  -(1/Real.sqrt (1-ν^2))*ν^3*(η+1)/((ν-1)*(1+ν*η))

/-- The finite elementary integral for both ingoing coordinate shifts.
It is smooth on each side of the horizon; its real logarithm is only
used away from the horizon factor. -/
def efPrimitive (ν η : ℝ) :=
  η/ν+(ν-1)/ν^2*Real.log (1+ν*η)

def timeShift (ν η : ℝ) :=
  Real.sqrt (2/(1-ν))*ν^3/(ν-1)^2*efPrimitive ν η

def angularShift (ν η : ℝ) :=
  -(1/Real.sqrt (1-ν^2))*ν^3/(ν-1)*efPrimitive ν η

end TruthMines.Results.BlackRingRigidity.RingModel
