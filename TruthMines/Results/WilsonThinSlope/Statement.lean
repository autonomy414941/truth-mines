module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Fin.VecNotation

/-!
# The one-loop flux integral for straight-link Wilson decimation

The integral is specified directly by its magnetic symbols. The two momenta
in the flux plane are coordinates 0 and 1. All momenta are in radians.
We use a common infrared exclusion radius in *coarse* units in both terms,
so its radius in the unblocked term is divided by the blocking factor.
-/

@[expose] public section

open Filter MeasureTheory
open Complex (I)
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

abbrev Axis := Fin 4
abbrev X := EuclideanSpace ℝ Axis
abbrev Jet := Fin 10 → ℂ
abbrev Block := Axis → Axis → Jet

/-- The entries encode the value, two first and three second derivatives
at zero flux, the linear flux coefficient and its two first derivatives,
and the quadratic flux coefficient (without a factorial). -/
def jet (a x y xx xy yy b bx by₁ bb : ℂ) : Jet :=
  ![a, x, y, xx, xy, yy, b, bx, by₁, bb]

/-- Multiplication for the magnetic translations of charge two. -/
def mul (a c : Jet) : Jet :=
  jet (a 0 * c 0)
    (a 1 * c 0 + a 0 * c 1)
    (a 2 * c 0 + a 0 * c 2)
    (a 3 * c 0 + 2 * a 1 * c 1 + a 0 * c 3)
    (a 4 * c 0 + a 1 * c 2 + a 2 * c 1 + a 0 * c 4)
    (a 5 * c 0 + 2 * a 2 * c 2 + a 0 * c 5)
    (a 6 * c 0 + a 0 * c 6 - I * (a 1 * c 2 - a 2 * c 1))
    (a 7 * c 0 + a 6 * c 1 + a 1 * c 6 + a 0 * c 7 -
      I * (a 3 * c 2 + a 1 * c 4 - a 4 * c 1 - a 2 * c 3))
    (a 8 * c 0 + a 6 * c 2 + a 2 * c 6 + a 0 * c 8 -
      I * (a 4 * c 2 + a 1 * c 5 - a 5 * c 1 - a 2 * c 4))
    (a 9 * c 0 + a 6 * c 6 + a 0 * c 9 -
      I * (a 7 * c 2 + a 1 * c 8 - a 8 * c 1 - a 2 * c 7) -
      (a 3 * c 5 - 2 * a 4 * c 4 + a 5 * c 3) / 2)

/-- Ordinary reciprocal through the second momentum derivative. -/
def recip (a : Jet) : Jet :=
  let r := (a 0)⁻¹
  jet r (-(r^2 * a 1)) (-(r^2 * a 2))
    (2 * r^3 * a 1 ^ 2 - r^2 * a 3) (2 * r^3 * a 1 * a 2 - r^2 * a 4)
    (2 * r^3 * a 2 ^ 2 - r^2 * a 5) 0 0 0 0

/-- Inverse up to linear flux. All blocks here have diagonal leading symbol. -/
def firstInv (a : Block) (i j : Axis) : Jet :=
  let p := recip (a i i)
  let q := recip (a j j)
  let v := a i j
  (if i = j then p else 0) +
    jet 0 0 0 0 0 0 (-(p 0 * v 6 * q 0))
      (-(p 1 * v 6 * q 0 + p 0 * v 7 * q 0 + p 0 * v 6 * q 1))
      (-(p 2 * v 6 * q 0 + p 0 * v 8 * q 0 + p 0 * v 6 * q 2)) 0

/-- Cancel the remaining quadratic term of the product on the left. -/
def inv (a : Block) (i j : Axis) : Jet :=
  let r := firstInv a
  r i j + jet 0 0 0 0 0 0 0 0 0
    (-((∑ l, mul (a i l) (r l j) 9) / a i i 0))

/-- The logarithmic orbital term, using the two momentum derivatives. -/
def orbital (a : Jet) : ℂ :=
  (a 3 * a 5 - a 4 ^ 2) / (2 * a 0 ^ 2) -
  (a 1 ^ 2 * a 5 - 2 * a 1 * a 2 * a 4 + a 2 ^ 2 * a 3) / (3 * a 0 ^ 3)

/-- Quadratic flux coefficient of the scalar magnetic logarithm. -/
def scalar (a : Jet) : ℝ :=
  (orbital a + a 9 / a 0 - a 6 ^ 2 / (2 * a 0 ^ 2)).re

/-- Quadratic flux coefficient of the trace of the magnetic logarithm. -/
def trace (a : Block) : ℝ :=
  (∑ i, (orbital (a i i) + a i i 9 / a i i 0).re) -
  (∑ i, ∑ j, (a i j 6 * a j i 6 / (2 * a i i 0 * a j j 0)).re)

def phase (t : ℝ) : ℂ := (Real.cos t : ℂ) + I * Real.sin t

/-- Free scalar. The increment in each plane momentum is multiplied by
`d` and the fine flux by `d^2`. The symbol is divided by `d^2`. -/
def lap (d : ℝ) (p : X) : Jet :=
  jet (∑ i, ((2 * Real.sin (p i / 2) / d : ℝ) : ℂ)^2)
    (2 * Real.sin (p 0) / (d : ℂ)) (2 * Real.sin (p 1) / (d : ℂ))
    (2 * Real.cos (p 0)) 0 (2 * Real.cos (p 1)) 0 0 0 0

def spin (d : ℝ) (p : X) : Jet :=
  let x := phase (p 0)
  let y := conj (phase (p 1))
  jet 0 0 0 0 0 0 (-I * (1 + x) * (1 + y))
    (d * x * (1 + y)) (-(d * y * (1 + x)))
    ((d : ℂ)^2 * (1 - x - y - x * y) / 2)

/-- The four components of the charged Wilson Hessian with all gauge
directions fixed by the divergence square. -/
def vector (d : ℝ) (p : X) : Block := fun i j =>
  if i = j then lap d p +
    if i = 0 then jet 0 0 0 0 0 0 (2 * Real.sin (p 1)) 0
      (2 * d * Real.cos (p 1)) (d^2 * (Real.cos (p 1) - 1) : ℝ)
    else if i = 1 then jet 0 0 0 0 0 0 (-2 * Real.sin (p 0))
      (-2 * d * Real.cos (p 0)) 0 (d^2 * (Real.cos (p 0) - 1) : ℝ)
    else 0
  else if i = 0 ∧ j = 1 then spin d p
  else if i = 1 ∧ j = 0 then fun l => conj (spin d p l)
  else 0

/-- One-axis data for functions with no explicit flux. -/
def line (i : Axis) (f a b : ℂ) : Jet :=
  jet f (if i = 0 then a else 0) (if i = 1 then a else 0)
    (if i = 0 then b else 0) 0 (if i = 1 then b else 0) 0 0 0 0

def wire (n : ℕ) (d : ℝ) (p : X) (i : Axis) : Jet :=
  (n : ℂ)⁻¹ • ∑ l ∈ Finset.range n,
    let a := phase (l * p i)
    let t := (l : ℂ) * d
    line i a (I * t * a) (-(t^2 * a))

def grad (r : ℝ) (k : X) (i : Axis) : Jet :=
  let a := phase (k i)
  line i ((1 - a) / (r : ℂ)) (-I * a) (r * a)

def dagger (a : Jet) : Jet := fun l => conj (a l)

def sandwich (c : Axis → Jet) (a : Block) : Block :=
  fun i j => mul (mul (c i) (a i j)) (dagger (c j))

abbrev Lattice := Axis → ℤ

def aliases (n : ℕ) : Finset Lattice :=
  Finset.Icc (fun _ => -((n / 2 : ℕ) : ℤ)) (fun _ => (((n - 1) / 2 : ℕ) : ℤ))

def fine (n : ℕ) (k : X) (h : Lattice) : X :=
  WithLp.toLp 2 fun i => (k i + 2 * π * h i) / n

/-- All aliases are retained. Each jet is written in units of the
local radius, held fixed when differentiating. -/
def propagator (n : ℕ) (k : X) : Block :=
  let d := ‖k‖ / n
  ∑ h ∈ aliases n,
    let p := fine n k h
    sandwich (wire n d p) (inv (vector d p))

def longitudinal (g : Axis → Jet) (p : Block) : Jet :=
  ∑ i, ∑ j, mul (mul (dagger (g i)) (inv p i j)) (g j)

/-- Full fine vector and two ghost contributions. -/
def bulk (k : X) : ℝ :=
  (2 * trace (vector ‖k‖ k) - 4 * scalar (lap ‖k‖ k)) / ‖k‖^4

/-- Straight-link constraint covariance and the residual coarse gradient. -/
def constraint (n : ℕ) (k : X) : ℝ :=
  let p := propagator n k
  (2 * trace p + 2 * scalar (longitudinal (grad ‖k‖ k) p)) / ‖k‖^4

def zone : Set X := {k | ∀ i, |k i| ≤ π}

def shell (a : ℝ) : Set X := {k ∈ zone | a < ‖k‖}

/-- Common infrared cutoff in coarse momentum units. -/
def regulated (n : ℕ) (ε : ℝ) : ℝ :=
  -(1 - ((n : ℝ)^4)⁻¹) / 4 +
    ((∫ k in shell (ε / n), bulk k) +
      (∫ k in shell ε, constraint n k)) / (2 * π)^4

/-- The zero-momentum integral exists for each fixed straight-link factor
and has a finite part after removal of its exact logarithmic term. -/
def Claim.straightSlope : Prop :=
  ∃ (Δ : ℕ → ℝ) (c : ℝ),
    (∀ n : ℕ, 2 ≤ n →
      (∀ ε : ℝ, 0 < ε → IntegrableOn bulk (shell (ε / n)) ∧
        IntegrableOn (constraint n) (shell ε)) ∧
      Tendsto (regulated n) (𝓝[>] 0) (𝓝 (Δ n))) ∧
    Tendsto (fun n : ℕ => Δ n + 65 / (12 * π^2) * Real.log n) atTop (𝓝 c)

end

end TruthMines.Results.WilsonThinSlope
