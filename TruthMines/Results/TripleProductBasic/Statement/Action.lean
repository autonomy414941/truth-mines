/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Physical

/-!
# The effective group in the unramified representation

Use the isomorphism of Hᵉ with GL₂³ × GL₁, writing the coordinates
as B and τ. Absorb the auxiliary GL₁ scalars a in gᵢ/aᵢ, Bᵢ/aᵢ
and τ/∏aᵢ.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

/-- The effective group on the spherical representations. The final
factor records the order of τ. Its unit part is central and compact. -/
abbrev Gamma := Groups v × (B → FinitePlaceGL 2 v) × Multiplicative ℤ

scoped instance : MeasurableSpace (Multiplicative ℤ) := borel _
scoped instance : BorelSpace (Multiplicative ℤ) := ⟨rfl⟩

def order (g : Gamma v) : ℤ := ∑ i, v.ord (Gn.det (g.2.1 i))

/-- Order of the similitude ν. -/
def grade (g : Gamma v) : ℤ := order v g - 2 * g.2.2.toAdd

/-- The case ξ = 1 in (3.4.3) of [G]. -/
def theta (g : Gamma v) : Gamma v :=
  (fun i => Gn.tinv (g.1 i),fun i => Gn.tinv (g.2.1 i),g.2.2⁻¹)

def embedding (h : FinitePlaceGL 2 v) : FinitePlaceGL 3 v :=
  Units.map (blockMatrix v) h

/-- The three paired rows and the tensor cube at the translate
of the base point. The initial tensor is the sum of the three tips. -/
def basePoint (g : Gamma v) : Ambient v :=
  (fun i j => ((g.2.1 i)⁻¹).val j 0,fun a =>
    power v (-g.2.2.toAdd) * ∑ i, ∏ j, (g.2.1 j).val (tip i j) (a j))

/-- Unitary pullback in the group picture. With the auxiliary
scalars removed, the character in (4.1.2) is 1/τ. -/
def generator (b : Physical v) (g : Gamma v) : ℂ :=
  (rootQ v : ℂ) ^ (g.2.2.toAdd + order v g) *
    b (basePoint v g) (fun i => (embedding v (g.2.1 i))⁻¹ * g.1 i)

abbrev Free := Triple v × LocalField v

def line (z : LocalField v) : FinitePlaceGL 2 v :=
  Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) z

/-- Representatives for the four free additive coordinates in the
upper unipotent group modulo the unipotent stabilizer. They record
the three differences of last roots and the sum of the short roots. -/
def input (z : Free v) : Gamma v :=
  let s : Triple v := Pi.single 0 z.2
  (fun i => shear v (z.1 i + s i), fun i => line v (s i),1)

end Fourier

end TruthMines.Results.TripleProductBasic
