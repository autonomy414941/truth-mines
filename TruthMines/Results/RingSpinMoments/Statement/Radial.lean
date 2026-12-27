module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Div

/-! Diagonal data of the balanced Pomeransky–Senkov rings, in units of length one. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments

/-- The parameters are the square root of the ring parameter ν and the
parameter λ. The zero value of the first includes the one-spin limit.
The lower endpoint for λ is included when it is positive. -/
structure RingData where
  z : ℝ
  l : ℝ
  z_nonneg : 0 ≤ z
  z_lt : z < 1
  l_pos : 0 < l
  lower : 2*z ≤ l
  upper : l < 1+z^2

namespace RingData

variable (r : RingData)

def nu : ℝ := r.z ^ 2

/-- The quartic in the radial part of the metric. -/
def G : ℂ[X] :=
  (1-X^2)*(1 + C (r.l:ℂ)*X + C (r.nu:ℂ)*X^2)

/-- H evaluated with its two arguments equal. -/
def diagonal : ℂ[X] :=
  let n := (r.nu:ℂ)
  let l := (r.l:ℂ)
  C (1 + l^2 - n^2) + C (2*l*(1+n))*X -
    C (2*l*n*(1+n))*X^3 + C (n*(1-l^2-n^2))*X^4

/-- The metric factor of the two-dimensional base after removing
the coordinate pole and restricting to the diagonal. -/
def P : ℂ[X] := C (2 / (1 - (r.nu:ℂ))^2) * r.diagonal

end RingData

/-- The operator on the diagonal radial scale of the end. -/
def radial (g p : ℂ[X]) := 2*g*derivative p - derivative g*p

/-- The ordinary differential equation on the rational function p/q,
with denominators cleared. -/
def Solves (g b p q : ℂ[X]) : Prop :=
  radial g p*q = 2*g*p*derivative q + b*q^2

end TruthMines.Results.RingSpinMoments
