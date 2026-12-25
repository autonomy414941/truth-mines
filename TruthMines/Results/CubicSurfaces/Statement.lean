module

public import TruthMines.Core.NumberTheory.AdelicPlaceCharges
public import TruthMines.Core.NumberTheory.SurfaceSieve.ProjectiveTangent

/-!
# Statement: Rational points off the lines on smooth cubic surfaces

States `Claim.manin_upper` (unconditional Manin upper exponent `O_{F, ε}(B^{1 + ε})`
off the rational lines for every smooth cubic surface over `ℚ`) and
`Claim.equal_sums_of_cubes` (optimal upper exponent `1 + ε` for nontrivial
positive integer solutions to `a³ + b³ = c³ + d³`).
-/

@[expose] public section

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section

namespace TruthMines.Results.CubicSurfaces

/-- The projective hypersurface has no singular point over the algebraic closure.
For a cubic the Euler identity puts every zero of the gradient on the surface. -/
def Smooth (F : Form) :=
  ∀ x : Vec (AlgebraicClosure ℚ), (∀ j, value (pderiv j F) x = 0) → x = 0

/-- Every rational direction giving a line of zeros through the lift is radial. -/
def OffLines (F : Form) (x : Point) : Prop :=
  ∀ v : Vec ℚ, (∀ t : ℚ, value F (fun i => (x i : ℚ) + t * v i) = 0) →
    ∃ c : ℚ, ∀ i, v i = c * x i

/-- No two of the integral vectors represent the same projective point. -/
def Separated (s : Finset Point) :=
  ∀ x ∈ s, ∀ y ∈ s, (∃ c : ℚ, ∀ i, (x i : ℚ) = c * y i) → x = y

/-- A positive, non-diagonal solution to `a³ + b³ = c³ + d³`. -/
structure Taxicab (x : Point) : Prop where
  pos : ∀ j, 0 < x j
  eq : x 0 ^ 3 + x 1 ^ 3 = x 2 ^ 3 + x 3 ^ 3
  first : x 0 ≠ x 2
  second : x 0 ≠ x 3

/-- Uniform in the height, for a fixed smooth cubic. The integral representatives
need neither primitivity nor a chosen sign. Only rational lines are removed. -/
def Claim.manin_upper : Prop :=
  ∀ {F : Form} {ε : ℝ}, F.IsHomogeneous 3 → Smooth F → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, Separated s →
      (∀ x ∈ s, x ≠ 0 ∧ Small B x ∧ eval x F = 0 ∧ OffLines F x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

/-- Every solution is counted, with ordered entries and arbitrary common factor. -/
def Claim.equal_sums_of_cubes : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point,
      (∀ x ∈ s, Taxicab x ∧ Small B x) → (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

end TruthMines.Results.CubicSurfaces
