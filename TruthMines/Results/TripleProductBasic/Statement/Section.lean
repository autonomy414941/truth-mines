/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Local

/-!
# Spherical chart conditions and an explicit decay estimate

In the row frame cᵢ = π^κᵢ wᵢ. The compact ambiguity acts by units,
by the three upper unipotents, and by changes of representative of
yᵢ modulo π^(aᵢ−bᵢ). The affine model tests the bottom rows and the
determinant, which here is a unit. The coordinate d must be integral.
See arXiv:2503.21648v3, (3.5.3), (3.6.4), (3.7.2) and Lemma 3.8.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

abbrev Domain := Angles v × Triple v × LocalField v

def smooth (f : Section v) : Prop :=
  ∀ x, IsLocallyConstant (fun z : Domain v => f x z.1 z.2.1 z.2.2)

def supported (f : Section v) : Prop :=
  ∀ x w y d, f x w y d ≠ 0 →
    x.integral ∧ ‖d‖ ≤ 1 ∧ ∀ i, ‖y i * power v (x.b i)‖ ≤ 1

def spherical (f : Section v) : Prop :=
  ∀ x w w' y y' d d' (ε : LocalField v) (u s t : Triple v),
    ‖ε‖ = 1 →
    (∀ i, ‖u i‖ = 1 ∧ ‖s i‖ ≤ 1 ∧ ‖t i‖ ≤ 1 ∧
      fiber v x w' i = ε * u i * fiber v x w i ∧
      y' i = (u i)⁻¹ * y i - s i + power v ((x.a i : ℤ) - x.b i) * t i) →
    d' = ε*d + ∑ i, fiber v x w' i * s i →
    f x w' y' d' = f x w y d

def standard (f : Section v) : Prop :=
  ∀ w y d, (∀ i, ‖y i‖ ≤ 1) → ‖d‖ ≤ 1 → f ⟨0,0,0,0⟩ w y d = 1

def width (x : Base) (y : Triple v) (i : B) : ℕ :=
  sInf {j : ℕ | x.b i ≤ x.a i + j ∧ ‖y i‖ ≤ v.step ^ j}

/-- Exponent of √q from the lower bound for Ξ in (4.2.4)–(4.2.7)
and Lemma 4.2, including the inverse Plücker density. -/
def gauge (x : Base) (y : Triple v) : ℤ :=
  x.mass + ∑ i, (2 * (x.a i : ℤ) + 4 * x.b i - width v x y i)

/-- A uniform exponential saving off the integral open orbit. -/
def decay (f : Section v) : Prop :=
  ∀ x w y d, 0 < x.mass →
    ‖f x w y d‖ ≤ 216 * (1 + (x.mass : ℝ)) ^ 45 *
      rootQ v ^ (gauge v x y - ((x.mass / 160 + 1 : ℕ) : ℤ))

end TruthMines.Results.TripleProductBasic
