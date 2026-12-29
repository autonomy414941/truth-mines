/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Bundle

/-!
# Coordinates and normalization of sections
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

/-!
## Reverse complementary weights for the spherical formula
-/

namespace Base

variable (x : Base)

/-- The remaining simple-root inequality for the Whittaker support. -/
@[expose] public def dominant (p : ℤ) : Prop := ∀ i, (x.b i : ℤ) - x.a i ≤ p + x.κ i

/-- Multiply by the inverse central character of the auxiliary torus,
then reverse and negate the GL₃ weight (T−a−b, a, b−p−κ). -/
@[expose] public def highest (p : ℤ) (i : B) : B → ℕ :=
  ![((x.T i : ℤ) + p + x.κ i - x.b i).toNat, x.T i - x.a i, x.a i + x.b i]

end Base

/-!
## Orders and widths in the spherical chart

The sum of row orders controls the decay budget. The joint coordinate
couples the three shears to the final additive variable.
-/

section

open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

@[expose] public def Base.mass (x : Base) := ∑ i, (x.κ i + x.T i)

@[expose] public def joint (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v) : LocalField v :=
  d + ∑ i, fiber v x w i * y i

@[expose] public def width (x : Base) (y : Triple v) (i : B) : ℕ :=
  sInf {j : ℕ | x.b i ≤ x.a i + j ∧ ‖y i‖ ≤ v.step ^ j}

/-- Exponent of √q from the lower bound for Ξ in (4.2.4)–(4.2.7)
and Lemma 4.2, including the inverse Plücker density. -/
@[expose] public def gauge (x : Base) (y : Triple v) : ℤ :=
  x.mass + ∑ i, (2 * (x.a i : ℤ) + 4 * x.b i - width v x y i)

end

/-!
## Shell integrals after the Iwasawa decomposition
-/

section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

@[expose] public def Base.orders (x : Base) (p : ℤ) (i : B) : B → ℤ :=
  ![(x.T i : ℤ) - x.a i - x.b i, x.a i, x.b i - p - x.κ i]

@[expose] public def radial (α : B → ℂˣ) (W : FinitePlaceGL 3 v → ℂ) (x : Base) (p : ℤ) (i : B) : ℂ :=
  q v ^ (-3 * ((x.a i : ℤ) + x.b i) + x.a i - x.b i + x.T i + p + x.κ i) *
    centralMonomial α (-(x.T i : ℤ)) *
    W (RankinSelberg.iwasawaDiagonal v (x.orders p i))

@[expose] public def oscillator (χ : Scale v) (x : Base) (p : ℤ) (z : Angular v)
    (w : Angles v) (y : Triple v) (d : LocalField v) : ℂ :=
  phase v χ (entry v p z * joint v x w y d)

@[expose] public def orbital (χ : Scale v) (f : Section v) (x : Base) (p : ℤ) : ℂ :=
  ∫ z, ∫ w, ∫ y, ∫ d, f x w y d * oscillator v χ x p z w y d
    ∂unitAdditiveHaar v ∂tensorHaar v ∂angularHaar v ∂angles v

@[expose] public def weight (P : Parameters) (α : Satake) (W : Functions v)
    (x : Base) (p : ℤ) : ℂ :=
  P.X ^ p * ∏ i, P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i *
    radial v (α i) (W i) x p i

@[expose] public def zeta (χ : Scale v) (f : Section v) (P : Parameters) (α : Satake)
    (W : Functions v) (t : Base × ℤ) : ℂ :=
  weight v P α W t.1 t.2 * orbital v χ f t.1 t.2

@[expose] public def fiberNorm (f : Section v) (x : Base) : ℝ :=
  ∫ z, ‖onChart v f x z‖ ∂volume v

/-- Absolute integrals, without using oscillatory cancellation. -/
@[expose] public def absolute (f : Section v) (P : Parameters) (α : Satake) (W : Functions v) : Prop :=
  Summable (fun t : Base × ℤ => ‖weight v P α W t.1 t.2‖ * fiberNorm v f t.1)

end

/-!
## Intermediate properties of a lift to all matrices
-/

section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

@[expose] public def charge (χ : Scale v) (T : Orders) (u : Uppers v) : ℂ :=
  phase v χ (-(∑ i, power v (T i) * (u i).val.val 0 1))

@[expose] public def compactRight (F : Bundle v) : Prop :=
  ∀ T κ w d g (k : CompactFactors v), F T κ w d (fun i => g i * (k i).val) = F T κ w d g

@[expose] public def radical (χ : Scale v) (F : Bundle v) : Prop :=
  ∀ T κ w d g (u : Uppers v), (∀ i, (u i).val.val 1 2 = 0) →
    F T κ w d (fun i => (u i).val * g i) = charge v χ T u * F T κ w d g

@[expose] public def integralModel (F : Bundle v) : Prop :=
  ∀ T κ w d g, F T κ w d g ≠ 0 →
    ‖d‖ ≤ 1 ∧ ∀ i, ‖(g i).val.det‖ = 1 ∧
      ∀ j : B, j ≠ 0 → ∀ l, ‖(g i).val j l‖ ≤ 1

@[expose] public def bundleSmooth (F : Bundle v) : Prop :=
  ∀ T κ, IsLocallyConstant (fun z : Angles v × LocalField v × Groups v =>
    F T κ z.1 z.2.1 z.2.2)

/-- The triangular compact stabilizer in the row frame. The scalar
diagonal unit in each GL₃ can be absorbed by right invariance. -/
@[expose] public def frameInvariant (F : Bundle v) : Prop :=
  ∀ T κ (w w' : Angles v) d g (ε : LocalField v) (u : Angles v) (s : Triple v),
    ‖ε‖ = 1 → (∀ i, ‖s i‖ ≤ 1 ∧
      (w' i).val.val = ε * (u i).val.val * (w i).val.val) →
    F T κ w' (ε*d + ∑ i, entry v (κ i) (w' i) * s i)
      (fun i => shear v (-s i) * Gn.diag ![1,1,(u i).val] * g i) = F T κ w d g

end

end TruthMines.Results.TripleProductBasic
