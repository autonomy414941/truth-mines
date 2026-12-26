module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Statement
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar factors of the metric and the two Killing-form invariants. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

variable (b : Parameters)

/-- Radial and angular factors with helical frequency ω. -/
def U (ω r : ℝ) := b.a - ω*b.A r
def W (ω x : ℝ) := 1 - b.a*ω*(1-x^2)
def B (ω r x : ℝ) := b.J x * b.U ω r ^ 2 - b.Δ r * b.W ω x ^ 2

/-- Equatorial numerator for half the trace of the squared endomorphism. -/
def electric (ω r : ℝ) :=
  (1-b.a*ω) * (b.Λ/3 * r^3 - b.M) + b.a*ω*r

def N (ω r : ℝ) := b.electric ω r ^ 2 - ω^2 * r^2 * b.Δ r

theorem norm (ω : ℝ) (p : V) :
    pair (b.metric p) (stationary ω) (stationary ω) =
      b.B ω (p 0) (p 1) / (b.Ξ^2 * b.σ (p 0) (p 1)) := by
  simp [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_four, metric, stationary, B, W, U]
  ring

theorem equator (ω r : ℝ) :
    b.B ω r 0 = b.U ω r ^ 2 - b.Δ r * (1 - b.a*ω)^2 := by
  simp [B,J,W]

theorem sigma_zero (r : ℝ) : b.σ r 0 = r^2 := by simp [σ]

theorem dDelta (r : ℝ) :
    HasDerivAt b.Δ (2*r*(1-b.Λ/3*r^2) - 2*b.Λ/3*r*b.A r - 2*b.M) r := by
  have h := (hasDerivAt_id' r).pow 2
  unfold Δ A
  convert ((h.add_const (b.a^2)).mul ((h.const_mul (b.Λ/3)).const_sub 1)).sub
    ((hasDerivAt_id' r).const_mul (2*b.M)) using 1
  simp only [Pi.pow_apply]
  ring

theorem dU (ω r : ℝ) : HasDerivAt (b.U ω) (-2*r*ω) r := by
  unfold U A
  convert ((((hasDerivAt_id' r).pow 2).add_const (b.a^2)).const_mul ω).const_sub b.a using 1
  ring

variable {b} {l u r x : ℝ}

theorem Exterior.xi (h : b.Exterior l u) : 0 < b.Ξ := by
  have := h.2.1
  unfold Ξ
  positivity

theorem Exterior.rad (h : b.Exterior l u) (hr : r ∈ Icc l u) : 0 < r :=
  h.2.2.1.trans_le hr.1

theorem Exterior.sig (h : b.Exterior l u) (hr : r ∈ Ioo l u) (x : ℝ) : 0 < b.σ r x := by
  have := h.rad (Ioo_subset_Icc_self hr)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos this) (by positivity)

theorem Exterior.delta (h : b.Exterior l u) (hr : r ∈ Ioo l u) : 0 < b.Δ r :=
  h.2.2.2.2.2.2.2.2 r hr

theorem Exterior.angular (h : b.Exterior l u) (hx : x ∈ Ioo (-1) 1) : 0 < b.J x := by
  have a : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have := h.2.1
  unfold J
  positivity

end Parameters
end TruthMines.Results.KerrDeSitterKillingObstruction
