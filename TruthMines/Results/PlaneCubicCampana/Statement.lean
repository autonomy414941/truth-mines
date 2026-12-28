-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.AdelicPlaceCharges
public import TruthMines.Core.NumberTheory.SurfaceSieve.ProjectiveTangent

/-!
# Statements for Campana Points off Rational Flex Tangent Lines on Smooth Plane Cubic Orbifolds

Declares the plane-cubic Campana point vocabulary (`CubicForm`, `PointP2`, `cValue`,
`SmoothCubic`, `IsMFull`, `IsPrimitiveP2`, `SmallP2`, `ProjectiveSeparatedP2`, `IsFlexLine`,
`OffFlexLines`, `diagCubic`) and the two headline claims (`plane_cubic_campana_upper` and
`diagCubic_campana_nonvacuous`).
-/

@[expose] public section

open Finset MvPolynomial TruthMines.Core.NumberTheory.AdelicPlaceCharges TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section

namespace TruthMines.Results.PlaneCubicCampana

abbrev CubicForm := MvPolynomial (Fin 3) ℤ

abbrev PointP2 := Fin 3 → ℤ

/-- Evaluation of an integer polynomial in `3` variables over any commutative ring `R`. -/
def cValue {R : Type} [CommRing R] (G : CubicForm) (u : Fin 3 → R) : R :=
  eval u (MvPolynomial.map (Int.castRingHom R) G)

/-- Non-singularity of the projective plane cubic `{F = 0} ⊂ ℙ²` over `ℚ̄`. -/
def SmoothCubic (F : CubicForm) : Prop :=
  ProjectiveSmooth F

/-- An integer `n` is `m`-full (`m`-powerful) if every prime `p` dividing `n` satisfies
`p^m ∣ n` (with `n = 0` included, corresponding to boundary points on `{F = 0}`). -/
def IsMFull (m : ℕ) (n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → ((p : ℤ) ^ m) ∣ n

/-- Primitive homogeneous integer coordinates in `ℤ³`: `gcd(|x₀|, |x₁|, |x₂|) = 1`. -/
def IsPrimitiveP2 (x : PointP2) : Prop :=
  (univ : Finset (Fin 3)).gcd (fun i => (x i).natAbs) = 1

/-- Naive projective height bound `max(|x₀|, |x₁|, |x₂|) ≤ B` on primitive coordinates. -/
def SmallP2 (B : ℕ) (x : PointP2) : Prop :=
  ∀ i : Fin 3, (x i).natAbs ≤ B

/-- Pairwise distinctness in `ℙ²(ℚ)` under `ℚˣ`-scaling. -/
def ProjectiveSeparatedP2 (s : Finset PointP2) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s,
    (∃ c : ℚ, c ≠ 0 ∧ ∀ i : Fin 3, (x i : ℚ) = c * (y i : ℚ)) → x = y

/-- A nonzero integer dual vector `a ∈ ℤ³ \ {0}` defines a `ℚ`-rational flex tangent line
`{∑ aᵢ xᵢ = 0} ⊂ ℙ²` of `{F = 0}` if the restriction of `F` to `{∑ aᵢ xᵢ = 0}` is a
rational scalar multiple `c · ℓ(x)³` of the cube of a `ℚ`-rational linear form `ℓ`. -/
def IsFlexLine (F : CubicForm) (a : Fin 3 → ℤ) : Prop :=
  a ≠ 0 ∧ ∃ (c : ℚ) (l : Fin 3 → ℚ),
    ∀ x : Fin 3 → ℚ, (∑ i : Fin 3, (a i : ℚ) * x i = 0) →
      cValue F x = c * (∑ i : Fin 3, l i * x i) ^ 3

/-- Exclusion of the finite union (at most `9` lines) of `ℚ`-rational flex tangent lines
of `{F = 0}`, which removes all accumulating rational lines of `(ℙ², (1 - 1/m) D_F)`. -/
def OffFlexLines (F : CubicForm) (x : PointP2) : Prop :=
  ∀ a : Fin 3 → ℤ, IsFlexLine F a → ∑ i : Fin 3, a i * x i ≠ 0

/-- The primitive diagonal ternary cubic form `X₀³ + 2 X₁³ + 4 X₂³ ∈ ℤ[X₀, X₁, X₂]`. -/
def diagCubic : CubicForm :=
  X 0 ^ 3 + 2 * X 1 ^ 3 + 4 * X 2 ^ 3

/-- **Log-Manin Upper Bound for Campana Points on Smooth Plane Cubic Orbifolds**:
for every smooth integral homogeneous ternary cubic `F`, each weight `m ∈ {2, 3}`, and every
`ε > 0`, there exists `C > 0` such that every finite set of projectively distinct primitive
integer triples of naive height `≤ B` with `m`-full `F(x)` lying off the `ℚ`-rational flex
tangent lines has cardinality at most `C * B^(3 / m + ε)`. -/
def Claim.plane_cubic_campana_upper : Prop :=
  ∀ {F : CubicForm}, F.IsHomogeneous 3 → SmoothCubic F →
    ∀ {m : ℕ}, m ∈ ({2, 3} : Set ℕ) → ∀ {ε : ℝ}, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset PointP2, ProjectiveSeparatedP2 s →
        (∀ x ∈ s, IsPrimitiveP2 x ∧ SmallP2 B x ∧ IsMFull m (eval x F) ∧ OffFlexLines F x) →
          (#s : ℝ) ≤ C * (B : ℝ) ^ (3 / (m : ℝ) + ε)

/-- Joint satisfiability and non-vacuity witness on `X₀³ + 2 X₁³ + 4 X₂³` at `[1 : 2 : 3]`
and `[-1 : -4 : 1]` (`F = ±125 = ±5³`, both `2`-full and `3`-full). -/
def Claim.diagCubic_campana_nonvacuous : Prop :=
  diagCubic.IsHomogeneous 3 ∧
    SmoothCubic diagCubic ∧
    ∃ s : Finset PointP2,
      #s = 2 ∧
      ProjectiveSeparatedP2 s ∧
      ∀ x ∈ s,
        IsPrimitiveP2 x ∧
        SmallP2 4 x ∧
        IsMFull 2 (eval x diagCubic) ∧
        IsMFull 3 (eval x diagCubic) ∧
        OffFlexLines diagCubic x

end TruthMines.Results.PlaneCubicCampana
