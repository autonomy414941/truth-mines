module

public import TruthMines.Results.WilsonThermalResponse.Ratios

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- One spatial derivative of a ratio of two heat extensions. -/
structure RatioJet where
  val : ℝ
  first : ℝ
  second : ℝ
  logFirst : ℝ
  logSecond : ℝ

namespace RatioJet

variable (u v : RatioJet)

/-- The numerator derivative divided by the denominator. -/
def numerator : ℝ := u.first + u.val * u.logFirst

/-- The numerator second derivative divided by the denominator. -/
def numerator₂ : ℝ :=
  u.second + 2 * u.first * u.logFirst + u.val * (u.logSecond + u.logFirst ^ 2)

/-- The heat time derivative of this component of the log ratio of the denominators. -/
def clockLog : ℝ :=
  (u.logSecond + v.logSecond + u.logFirst ^ 2 + v.logFirst ^ 2) / 2

/-- The derivative of a product of two opposite heat flows, divided by the vacuum density. -/
def clockPair : ℝ :=
  (u.numerator₂ * v.val - u.val * v.numerator₂) / 2

def current : ℝ := v.val * u.first - u.val * v.first +
  u.val * v.val * (u.logFirst - v.logFirst)

def current' : ℝ := v.val * u.second - u.val * v.second +
  (u.first * v.val + u.val * v.first) * (u.logFirst - v.logFirst) +
  u.val * v.val * (u.logSecond - v.logSecond)

theorem continuity :
    u.clockPair v = (u.current' v + (u.logFirst + v.logFirst) * u.current v) / 2 := by
  unfold clockPair numerator₂ current' current
  ring

/-- The corresponding summand of minus twice the Laplacian of the vacuum square
root divided by that square root. -/
def potential : ℝ :=
  -(u.logSecond + v.logSecond) - (u.logFirst + v.logFirst) ^ 2 / 2

/-- Weighted divergence term. The logarithm is that of the ratio of the two
vacuum heat extensions. -/
def divergence (l : ℝ) : ℝ :=
  ((u.logSecond + v.logSecond) * u.val * v.val +
   (u.logFirst + v.logFirst) * (u.first * v.val + u.val * v.first) -
   (u.logFirst - v.logFirst) * u.current v - l * u.current' v +
   (u.logFirst + v.logFirst) *
     ((u.logFirst + v.logFirst) * u.val * v.val - l * u.current v)) / 2

/-- Local identity before any space or clock integration. -/
theorem flux (l : ℝ) :
    u.numerator * v.numerator =
      u.first * v.first + u.val * v.val * u.potential v +
      (u.val * v.val * u.clockLog v + l * u.clockPair v) + u.divergence v l := by
  rw [continuity]
  unfold numerator potential clockLog divergence current
  ring

end RatioJet

/-- Cancel the magnetic contribution at the two spherical boundaries. -/
theorem eliminateMagnetic {b q dq field velocity mixed residual left right : ℝ}
    (hstep : 2 * b * dq = 2 * b * q * field + velocity)
    (hstrip : velocity = mixed + residual + (right - left))
    (hleft : left = b * q * field) (hright : right = -left) :
    2 * b * dq = mixed + residual := by
  linarith only [hstep, hstrip, hleft, hright]

end TruthMines.Results.WilsonThermalResponse
