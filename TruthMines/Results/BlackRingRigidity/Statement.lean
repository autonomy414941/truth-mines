module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus

/-! Smooth stationary rigidity near every centrifugally balanced rotating
five-dimensional Emparan–Reall S¹ × S² black-ring exterior (0 < ν < 1).
Use a pole-free global ingoing stationary Cartesian chart taking the compact
S¹ × S² horizon to rho ν x = 1 and approaching Minkowski space at infinity. -/

@[expose] public section
noncomputable section

open Set Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff

namespace TruthMines.Results.BlackRingRigidity

abbrev I := Fin 5
abbrev E := I → ℝ
abbrev MetricField := E → Matrix I I ℝ

def e (i : I) : E := Pi.single i 1

def shift (s : ℝ) (x : E) : E := x + s • e 0

def u1 (x : E) : ℝ := x 1 ^ 2 + x 2 ^ 2

def u2 (x : E) : ℝ := x 3 ^ 2 + x 4 ^ 2

def sigma0 (x : E) : ℝ := Real.sqrt ((u1 x + u2 x - 1) ^ 2 + 4 * u1 x)

/-- Dimensionless C-metric horizon-normalized level function (-1 / (ν y)).
The level set `rho ν x = 1` at `x 0 = 0` is a smooth embedded S¹ × S² in ℝ⁴. -/
def rho (ν : ℝ) (x : E) : ℝ := sigma0 x / (ν * (u1 x + u2 x + 1))

def exterior (ν : ℝ) : Set E := {x | 1 < rho ν x}

/-- Pole-free global Cartesian ingoing Eddington–Finkelstein form of the
centrifugally balanced rotating 5D Emparan–Reall S¹ × S² black ring (0 < ν < 1),
smooth across the S¹ × S² horizon `rho ν x = 1`, both S²-axes `u1 = 0`, and
the S¹-ring axis `u2 = 0`, and O(|x_sp|⁻²)-asymptotic to diag(-1, 1, 1, 1, 1). -/
def reference (ν : ℝ) : MetricField := fun x i j =>
  let u₁ := u1 x
  let u₂ := u2 x
  let s₀ := sigma0 x
  let invS₀ := 1 / s₀
  let invS₀2 := invS₀ ^ 2
  let ξ := -(u₁ + u₂ - 1) * invS₀
  let η := -(u₁ + u₂ + 1) * invS₀
  let um := u₁ - u₂ + 1
  let dv := fun k : I => e 0 k
  let du₁ := fun k : I => 2 * x 1 * e 1 k + 2 * x 2 * e 2 k
  let du₂ := fun k : I => 2 * x 3 * e 3 k + 2 * x 4 * e 4 k
  let om12 := fun k : I => -x 2 * e 1 k + x 1 * e 2 k
  let om34 := fun k : I => -x 4 * e 3 k + x 3 * e 4 k
  let dξ := fun k : I => -(um * du₁ k + 2 * u₁ * du₂ k) * invS₀2
  let dη := fun k : I => -(-2 * u₂ * du₁ k + um * du₂ k) * invS₀2
  let fx := 1 + 2 * ν * ξ + ν ^ 2
  let fy := 1 + 2 * ν * η + ν ^ 2
  let pBy :=
    ν ^ 4 * η ^ 2 - ν ^ 4 * η + 2 * ν ^ 3 * ξ ^ 2 * η + 2 * ν ^ 3 * ξ ^ 2 -
    8 * ν ^ 3 * ξ * η + 3 * ν ^ 3 * η ^ 2 + 2 * ν ^ 3 * η - ν ^ 3 -
    2 * ν ^ 2 * ξ ^ 2 * η + 6 * ν ^ 2 * ξ ^ 2 - 4 * ν ^ 2 * ξ * η -
    4 * ν ^ 2 * ξ + 3 * ν ^ 2 * η ^ 2 + ν ^ 2 - 4 * ν * ξ * η +
    4 * ν * ξ + ν * η ^ 2 - ν - η + 1
  let qQuo := ν ^ 2 * (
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
  let gvv := -fy / fx
  let bx := (1 + ν * ξ) / (1 - ν)
  let qx := ν ^ 2 / ((1 - ν) * (1 + ν * ξ))
  let by_ := -pBy / ((1 - ν) ^ 2 * (η - 1) * fx)
  let qy := qQuo / ((1 - ν) ^ 4 * (1 + ν) * (η - 1) ^ 2 * fx)
  let cvOm := Real.sqrt (2 * (1 + ν)) * (8 * ν * (1 + ν) * invS₀2) /
    ((1 - ν) * (η - 1) * fx)
  let cvEta := Real.sqrt (2 / (1 - ν)) * (4 * ν ^ 3 * (η + 1) * invS₀) /
    ((ν - 1) * fx)
  let cOmEta := (1 / Real.sqrt (1 - ν ^ 2)) *
    (4 * ν ^ 3 * (η + 1) * ((ν ^ 2 + 1) * (η - 1) + 2 * ν * (ξ ^ 2 - 2 * ξ + η)) * invS₀) /
    ((1 - ν) ^ 2 * (η - 1) * fx)
  let e12 := um ^ 2 * invS₀2 * (e 1 i * e 1 j + e 2 i * e 2 j) +
    4 * u₂ * invS₀2 * om12 i * om12 j +
    (1 / 2 : ℝ) * um * invS₀2 * (du₁ i * du₂ j + du₁ j * du₂ i) +
    u₁ * invS₀2 * du₂ i * du₂ j
  let e34 := um ^ 2 * invS₀2 * (e 3 i * e 3 j + e 4 i * e 4 j) +
    4 * u₁ * invS₀2 * om34 i * om34 j -
    (1 / 2 : ℝ) * um * invS₀2 * (du₁ i * du₂ j + du₁ j * du₂ i) +
    u₂ * invS₀2 * du₁ i * du₁ j
  gvv * dv i * dv j + bx * e12 + by_ * e34 + qx * dξ i * dξ j + qy * dη i * dη j +
    (1 / 2 : ℝ) * cvOm * (dv i * om34 j + om34 i * dv j) +
    (1 / 2 : ℝ) * cvEta * (dv i * dη j + dη i * dv j) +
    (1 / 2 : ℝ) * cOmEta * (om34 i * dη j + dη i * om34 j)

def D (i : I) (f : E → ℝ) (x : E) : ℝ := Coordinate.partialAlong e i f x

def form (m : Matrix I I ℝ) (u v : E) : ℝ := ∑ i, ∑ j, m i j * u i * v j

/-- The open domain includes a two-sided neighborhood of the S¹ × S² null cylinder. -/
structure StationaryVacuum (ν : ℝ) (g : MetricField) (U : Set E) : Prop where
  domain : IsOpen U
  covers : ∀ x, 1 ≤ rho ν x → x ∈ U
  invariant : ∀ s, MapsTo (shift s) U U
  stationary : ∀ s, ∀ x ∈ U, g (shift s x) = g x
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U
  symmetric : ∀ x ∈ U, (g x).IsSymm
  determinant : ∀ x ∈ U, (g x).det < 0
  spatial : ∀ x ∈ U, ∀ u : E, u 0 = 0 → u ≠ 0 → 0 < form (g x) u u
  vacuum : ∀ x ∈ U, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0
  null : ∀ x, rho ν x = 1 →
    form (g x)⁻¹ (fun i => D i (rho ν) x) (fun i => D i (rho ν) x) = 0

/-- Uniform component bounds: C⁰ on the whole exterior, C¹ on the compact
toroidal shell covering the ergoregion, and C² on the inner horizon shell. -/
def Close (ν : ℝ) (g h : MetricField) (ε : ℝ) : Prop :=
  ∀ x, 1 ≤ rho ν x → ∀ i j,
    let f := fun y => g y i j - h y i j
    |f x| < ε ∧ (rho ν x ≤ 4 / (1 + ν) ^ 2 → ∀ k, |D k f x| < ε) ∧
      (rho ν x ≤ 2 / (1 + ν) → ∀ k l, |D k (D l f) x| < ε)

/-- An effective isometric action of ℝ/ℤ on the entire open S¹ × S² exterior. -/
def Rotation (ν : ℝ) (g : MetricField) (F : ℝ → E → E) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.1 p.2) (univ ×ˢ exterior ν) ∧
  (∀ s, MapsTo (F s) (exterior ν) (exterior ν)) ∧
  (∀ x ∈ exterior ν, F 0 x = x) ∧
  (∀ s t, ∀ x ∈ exterior ν, F (s + t) x = F s (F t x)) ∧
  (∀ s, (∀ x ∈ exterior ν, F s x = x) ↔ ∃ n : ℤ, s = n) ∧
  (∀ s t, ∀ x ∈ exterior ν, F s (shift t x) = shift t (F s x)) ∧
  (∀ s, ∀ x ∈ exterior ν, ∀ u v,
    form (g (F s x)) (fderiv ℝ (F s) x u) (fderiv ℝ (F s) x v) = form (g x) u v)

/-- No Killing collar, pseudoconvex sweep hypothesis, angular analyticity,
outer collar, or asymptotic derivative bound is supplied. -/
def Claim.smoothRigidity : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (g : MetricField) (U : Set E), StationaryVacuum ν g U →
      Close ν g (reference ν) ε →
        ∃ F, Rotation ν g F

end TruthMines.Results.BlackRingRigidity
