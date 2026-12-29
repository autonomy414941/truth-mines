module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus

/-! Smooth stationary rigidity near every rotating subextremal five-dimensional
Myers–Perry exterior. Use a stationary identification taking the outer horizon
to r = 1. The time coordinate is ingoing time minus r. -/

@[expose] public section
noncomputable section

open Set Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff

namespace TruthMines.Results.MyersPerryRigidity

abbrev I := Fin 5
abbrev E := I → ℝ
abbrev MetricField := E → Matrix I I ℝ

def e (i : I) : E := Pi.single i 1

def shift (s : ℝ) (x : E) : E := x + s • e 0

def r (x : E) : ℝ := Real.sqrt (∑ i : Fin 4, x i.succ ^ 2)

def exterior : Set E := {x | 1 < r x}

/-- Ingoing Myers–Perry form on Cartesian sphere coordinates n = x/r.
The two rotation planes are (1,2) and (3,4). -/
def reference (a b : ℝ) : MetricField := fun x i j =>
  let n := fun k : I => x k / r x
  let dr := fun k : I => if k = 0 then (0 : ℝ) else n k
  let dv := fun k : I => e 0 k + dr k
  let dn := fun k l : I => (e l k - n k * dr l) / r x
  let spin := fun l : I =>
    a * (n 1 * dn 2 l - n 2 * dn 1 l) + b * (n 3 * dn 4 l - n 4 * dn 3 l)
  let σ := r x ^ 2 + a^2 * (n 3 ^ 2 + n 4 ^ 2) + b^2 * (n 1 ^ 2 + n 2 ^ 2)
  (-dv i) * dv j + dr i * (dv j - spin j) + dr j * (dv i - spin i) +
    (r x ^ 2 + a^2) * (dn 1 i * dn 1 j + dn 2 i * dn 2 j) +
    (r x ^ 2 + b^2) * (dn 3 i * dn 3 j + dn 4 i * dn 4 j) +
    (1 + a^2) * (1 + b^2) / σ * (dv i - spin i) * (dv j - spin j)

def D (i : I) (f : E → ℝ) (x : E) : ℝ := Coordinate.partialAlong e i f x

def form (m : Matrix I I ℝ) (u v : E) : ℝ := ∑ i, ∑ j, m i j * u i * v j

/-- The open domain includes a two-sided neighborhood of the null cylinder. -/
structure StationaryVacuum (g : MetricField) (U : Set E) : Prop where
  domain : IsOpen U
  covers : ∀ x, 1 ≤ r x → x ∈ U
  invariant : ∀ s, MapsTo (shift s) U U
  stationary : ∀ s, ∀ x ∈ U, g (shift s x) = g x
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U
  symmetric : ∀ x ∈ U, (g x).IsSymm
  determinant : ∀ x ∈ U, (g x).det < 0
  spatial : ∀ x ∈ U, ∀ u : E, u 0 = 0 → u ≠ 0 → 0 < form (g x) u u
  vacuum : ∀ x ∈ U, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0
  null : ∀ x, r x = 1 → form (g x)⁻¹ (fun i => D i r x) (fun i => D i r x) = 0

/-- Uniform component bounds. Only the inner shell needs second derivatives. -/
def Close (g h : MetricField) (R ε : ℝ) : Prop :=
  ∀ x, 1 ≤ r x → ∀ i j,
    let f := fun y => g y i j - h y i j
    |f x| < ε ∧ (r x ≤ R → ∀ k, |D k f x| < ε) ∧
      (r x ≤ 2 → ∀ k l, |D k (D l f) x| < ε)

/-- An effective isometric action of ℝ/ℤ on the entire open exterior. -/
def Rotation (g : MetricField) (F : ℝ → E → E) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.1 p.2) (univ ×ˢ exterior) ∧
  (∀ s, MapsTo (F s) exterior exterior) ∧
  (∀ x ∈ exterior, F 0 x = x) ∧
  (∀ s t, ∀ x ∈ exterior, F (s + t) x = F s (F t x)) ∧
  (∀ s, (∀ x ∈ exterior, F s x = x) ↔ ∃ n : ℤ, s = n) ∧
  (∀ s t, ∀ x ∈ exterior, F s (shift t x) = shift t (F s x)) ∧
  (∀ s, ∀ x ∈ exterior, ∀ u v,
    form (g (F s x)) (fderiv ℝ (F s) x u) (fderiv ℝ (F s) x v) = form (g x) u v)

/-- No Killing collar, sweep, angular regularity or asymptotic derivative bound is supplied. -/
def Claim.smoothRigidity : Prop :=
  ∀ a b : ℝ, 0 < a^2 + b^2 → a^2 * b^2 < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
      Close g (reference a b) (2 + (1 + a^2) * (1 + b^2)) ε →
        ∃ F, Rotation g F

end TruthMines.Results.MyersPerryRigidity
