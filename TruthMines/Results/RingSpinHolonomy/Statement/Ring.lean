module

public import TruthMines.Results.RingSpinHolonomy.Statement.SpinLift
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Circular section of the Pomeransky–Senkov ring, expanded about the finite axis intersection. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

namespace PS

/-- Parameters λ = l and ν = z² in hep-th/0612005. -/
structure Ring where
  l : ℝ
  z : ℝ

namespace Ring

variable (q : Ring)

def n : ℝ := q.z^2
def P : ℝ := 1 + q.n + q.l
def Q : ℝ := 1 + q.n - q.l
def gap : ℝ := 1 - q.n
def root : ℝ := Real.sqrt ((1 + q.n)^2 - q.l^2)

def D (x : ℝ) := 1 + q.l*x + q.n*x^2

def H (x y : ℝ) : ℝ :=
  1 + q.l^2 - q.n^2 + 2*q.l*q.n*(1-x^2)*y + 2*q.l*x*(1-y^2*q.n^2) +
    x^2*y^2*q.n*(1-q.l^2-q.n^2)

/-- Squared polar radii u = 1-x and v = -1-y. The scale k is set to one
in the polar coefficients. The inverse scale enters below in the
orthonormal frame. -/
def A (u v : ℝ) : ℝ :=
  8*q.H (1-u) (-1-v) / ((2-u+v)^2 * q.gap^2 * (2-u) * q.D (1-u))

def B (u v : ℝ) : ℝ :=
  8*q.H (1-u) (-1-v) / ((2-u+v)^2 * q.gap^2 * (2+v) * q.D (-1-v))

def f (u v : ℝ) : ℝ := q.H (-1-v) (1-u) / q.H (1-u) (-1-v)

/-- The regularized shift components g(t,φ)/u and g(t,ψ)/v. -/
def shiftP (u v : ℝ) : ℝ :=
  2*q.l*q.root * (2-u) * (-1-v) * q.z / q.H (1-u) (-1-v)

def shiftQ (u v : ℝ) : ℝ :=
  let x := 1-u
  let y := -1-v
  (-2)*q.l*q.root * (1+q.l-q.n + x^2*y*q.n*(1-q.l-q.n) + 2*q.n*x*(1-y)) /
    (q.Q * q.H x y)

/-- The pure angular coefficients on the two axes. Dividing the
azimuthal metric by the squared radius cancels the coordinate zero. -/
def angularP (u : ℝ) : ℝ :=
  2*q.D (1-u)*q.Q^2 / ((2-u)*q.H (-1) (1-u)) -
  u * q.shiftP u 0 ^ 2 / q.f u 0

def angularQ (v : ℝ) : ℝ :=
  2*q.D (-1-v)*q.P^2 / ((2+v)*q.H (-1-v) 1) -
  v * q.shiftQ 0 v ^ 2 / q.f 0 v

/-- Value of J/(uv) at the finite corner x=1, y=-1. -/
def J : ℝ :=
  -4*q.l*q.z * (1 + q.l^2 - q.n^2 + q.n*(1 - q.l^2 - q.n^2)) / q.gap^2

def cross : ℝ := -q.shiftP 0 0 * q.shiftQ 0 0 / q.f 0 0 - q.J / q.H (-1) 1

def rates (s : ℝ) : Pair :=
  (s * (q.shiftP 0 0 / q.A 0 0), s * (q.shiftQ 0 0 / q.B 0 0))

/-- The second-order Cartesian metric, normalized at the center. -/
def polar (s : ℝ) : Polar where
  pp := s^2 * (deriv (fun u => q.A u 0) 0 / q.A 0 0 ^ 2)
  qq := s^2 * (deriv (q.B 0) 0 / q.B 0 0 ^ 2)
  cp := s^2 * (deriv q.angularP 0 / q.A 0 0 ^ 2)
  cq := s^2 * (deriv q.angularQ 0 / q.B 0 0 ^ 2)
  pq := s^2 * (deriv (q.A 0) 0 / (q.A 0 0 * q.B 0 0))
  qp := s^2 * (deriv (fun u => q.B u 0) 0 / (q.A 0 0 * q.B 0 0))
  cross := s^2 * (q.cross / (q.A 0 0 * q.B 0 0))

end Ring

def ring (t z : ℝ) : Ring := ⟨t * (1 + z^2),z⟩
def ratio (z : ℝ) : ℝ := 2*z / (1+z^2)

/-- An invariant line for the two mixed spin curvatures is necessary for
a projectively parallel spinor. s is the inverse of the ring length k. -/
def Compatible {n : ℕ} (q : Ring) (A : Law n) (r : ℝ → Extra n × Extra n) (s : ℝ) : Prop :=
  let F := (q.polar s).modified (q.rates s) (s^3 • r s) A
  CommonLine (F 0 2) (F 1 2)

end PS

end TruthMines.Results.RingSpinHolonomy
