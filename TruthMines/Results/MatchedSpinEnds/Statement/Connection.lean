module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! Stationary spin connection and its curvature on a complex null plane. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

abbrev Ix := Fin 4
abbrev Slots (n : ℕ) := Fin n → ℝ
abbrev V := Ix → ℝ
abbrev Vectors := Ix → ℝ × ℝ
abbrev Low := Ix → ℝ × ℝ × ℝ
abbrev Even (m : ℕ) := Slots m × (Ix → Ix → ℝ × ℝ)
abbrev Odd (m n : ℕ) := Slots n × (Ix → Slots m)
abbrev Top (n : ℕ) := Ix → Slots n

/-- In a spatial orthonormal frame the arguments are a scalar, the two
vectors X and dN, further even tensors and further odd tensors. Index
the latter by any finite sets of components. -/
abbrev Input (m n : ℕ) := ℝ × Vectors × Slots m × Slots n

/-- Bundle a value and its four covariant derivatives in a parallel frame.
The groups collect terms of similar decay on the end. The two vector
slots and the derivative of the scalar form the first group. -/
abbrev Point (m n : ℕ) := ℝ × Low × Even m × Odd m n × Top n

variable {m n : ℕ}

def value (p : Point m n) : Input m n :=
  (p.1, fun i => (p.2.1 i).2, p.2.2.1.1, p.2.2.2.1.1)

def velocity (p : Point m n) (i : Ix) : Input m n :=
  ((p.2.1 i).1, p.2.2.1.2 i, p.2.2.2.1.2 i, p.2.2.2.2 i)

/-- Components of an arbitrary endomorphism-valued connection correction
on the two vectors U = e₀ + i e₁ and V = e₂ + i e₃. False selects U.
Row and column are spin indices. -/
abbrev Law (m n : ℕ) := Bool → Ix → Ix → Input m n → ℂ

def du (a : Input m n → ℂ) (p : Point m n) : ℂ :=
  fderiv ℝ a (value p) (velocity p 0) + I * fderiv ℝ a (value p) (velocity p 1)

def dv (a : Input m n → ℂ) (p : Point m n) : ℂ :=
  fderiv ℝ a (value p) (velocity p 2) + I * fderiv ℝ a (value p) (velocity p 3)

/-- The last row of (d^∇ A + A ∧ A)(U,V), including all four intermediate
spin weights. The chiral subspaces use indices (0,3) and (1,2). -/
def correction (A : Law m n) (k : Ix) (p : Point m n) : ℂ :=
  du (A true 3 k) p - dv (A false 3 k) p +
    ∑ j, (A false 3 j (value p) * A true j k (value p) -
      A true 3 j (value p) * A false j k (value p))

end TruthMines.Results.MatchedSpinEnds
