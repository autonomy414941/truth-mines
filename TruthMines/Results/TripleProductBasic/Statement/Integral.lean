/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Section
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanShalika

/-!
# Zeta integral in spherical coordinates

Use the second integral in (5.2.5) of arXiv:2503.21648v3 after
Iwasawa reduction as in (6.2.4). Keep the lower unipotent variables
and the last tensor coordinate, without doing any Fourier transforms.
The Haar volume of a right coset is q^(-3(a+b)), and each such
coset occupies volume q^(b-a) in the lower unipotent coordinate.
The factor q^(T+p+κ) accounts for the powers in (6.2.4) absorbed
by X,Y,Z and the half modulus. The auxiliary GL₁ function is
the inverse central character, as in (1.3.1).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

abbrev Satake := B → B → ℂˣ
abbrev Functions := B → FinitePlaceGL 3 v → ℂ

def unramified (χ : Scale v) (α : Satake) (W : Functions v) : Prop :=
  ∀ i, IsSphericalWhittaker v (conductorScaledCharacter v χ.val) (W i) ∧
    HasMinusculeEigenvalues v (α i) (W i)

def Base.orders (x : Base) (p : ℤ) (i : B) : B → ℤ :=
  ![(x.T i : ℤ) - x.a i - x.b i, x.a i, x.b i - p - x.κ i]

def radial (α : B → ℂˣ) (W : FinitePlaceGL 3 v → ℂ) (x : Base) (p : ℤ) (i : B) : ℂ :=
  q v ^ (-3 * ((x.a i : ℤ) + x.b i) + x.a i - x.b i + x.T i + p + x.κ i) *
    centralMonomial α (-(x.T i : ℤ)) *
    W (RankinSelberg.iwasawaDiagonal v (x.orders p i))

def oscillator (χ : Scale v) (x : Base) (p : ℤ) (z : Angular v)
    (w : Angles v) (y : Triple v) (d : LocalField v) : ℂ :=
  phase v χ (entry v p z * joint v x w y d)

def orbital (χ : Scale v) (f : Section v) (x : Base) (p : ℤ) : ℂ :=
  ∫ z, ∫ w, ∫ y, ∫ d, f x w y d * oscillator v χ x p z w y d
    ∂unitAdditiveHaar v ∂tensorHaar v ∂angularHaar v ∂angles v

def weight (P : Parameters) (α : Satake) (W : Functions v)
    (x : Base) (p : ℤ) : ℂ :=
  P.X ^ p * ∏ i, P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i *
    radial v (α i) (W i) x p i

def zeta (χ : Scale v) (f : Section v) (P : Parameters) (α : Satake)
    (W : Functions v) (t : Base × ℤ) : ℂ :=
  weight v P α W t.1 t.2 * orbital v χ f t.1 t.2

end TruthMines.Results.TripleProductBasic
