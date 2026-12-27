/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Convergence
public import TruthMines.Results.TripleProductBasic.Shapes

/-!
# Shell integrals after the Iwasawa decomposition
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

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

end TruthMines.Results.TripleProductBasic
